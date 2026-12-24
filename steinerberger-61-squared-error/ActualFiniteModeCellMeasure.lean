/- SPDX-License-Identifier: MIT -/
import ActualFiniteModePhysicalCell
import FiniteModeCellPerturbation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology BigOperators Interval ENNReal
namespace SineResonance
open SineSquareTail Stein61Rate Stein61 Stein61Fourier SingleModeSuperquadratic

theorem finiteModeTail_measurable (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ) :
    Measurable (finiteModeTail S b n) := by
  unfold finiteModeTail
  apply Finset.measurable_sum
  intro m hm
  apply measurable_const.mul
  unfold cosTailError Stein61.cosHarmonic
  fun_prop

theorem finiteModeTail_periodic (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ) :
    Function.Periodic (finiteModeTail S b n) 1 := by
  intro x
  unfold finiteModeTail
  apply Finset.sum_congr rfl
  intro m hm
  rw [show (m:ℝ)*(x+1)=(m:ℝ)*x+(m:ℝ) by ring]
  have h := (cosTailError_periodic_exact n).nat_mul m ((m:ℝ)*x)
  simpa using congrArg (fun z=>b m*z) h

theorem finiteModeTail_power_integrableOn (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ) (hn : 2≤n)
    (hm : ∀ m∈S,0<m) (p a d : ℝ) (hp : 0<p) (had : a≤d) :
    IntegrableOn (fun x=>|finiteModeTail S b n x|^p) (Icc a d) := by
  have hi (m : ℕ) (hm' : m∈S) :
      IntegrableOn (fun x=>|cosTailError n ((m:ℝ)*x)|^p) (Icc a d) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le had).1 (pairTailPower_intervalIntegrable n m hn (hm m hm') p hp a d)
  have hsum : Integrable (fun x=>∑ m∈S,|cosTailError n ((m:ℝ)*x)|^p) (volume.restrict (Icc a d)) :=
    integrable_finsetSum S hi
  apply (hsum.const_mul ((finiteModeCoeffMass S b)^p)).mono'
  · have h := finiteModeTail_measurable S b n
    exact (show Measurable (fun x=>|finiteModeTail S b n x|^p) by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    unfold finiteModeTail
    apply weighted_finset_power_bound S b _ p _ hp (by positivity)
    intro m hm'
    exact Finset.single_le_sum (f:=fun j : ℕ=>|cosTailError n ((j:ℝ)*x)|^p) (fun _ _=>by positivity) hm'

def finiteModeCellDensity (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ) (p x : ℝ) : ℝ :=
    (n:ℝ)* |finiteModeTail S b n x|^p
def finiteModeCellMeasure (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ) (p r δ : ℝ) : Measure ℝ :=
    if 2≤n then (volume.restrict (Icc (r-δ) (r+δ))).withDensity (fun x=>ENNReal.ofReal (finiteModeCellDensity S b n p x)) else 0

theorem finiteModeCellDensity_integrable (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ) (hn : 2≤n)
    (hm : ∀ m∈S,0<m) (p r δ : ℝ) (hp : 0<p) (hδ : 0≤δ) :
    Integrable (finiteModeCellDensity S b n p) (volume.restrict (Icc (r-δ) (r+δ))) :=
  (finiteModeTail_power_integrableOn S b n hn hm p _ _ hp (by linarith)).const_mul _

theorem finiteModeCellDensity_nonneg (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ) (p x : ℝ) :
    0≤finiteModeCellDensity S b n p x := by unfold finiteModeCellDensity; positivity

theorem finiteModeCellMeasure_integral (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ) (hn : 2≤n)
    (hm : ∀ m∈S,0<m) (p r δ : ℝ) (hp : 0<p) (hδ : 0≤δ) (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂finiteModeCellMeasure S b n p r δ)=
      (n:ℝ)*(∫ x in r-δ..r+δ,ψ x* |finiteModeTail S b n x|^p) := by
  have hf := finiteModeCellDensity_integrable S b n hn hm p r δ hp hδ
  unfold finiteModeCellMeasure
  rw [if_pos hn,integral_withDensity_eq_integral_toReal_smul₀ hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) ψ]
  simp_rw [ENNReal.toReal_ofReal (finiteModeCellDensity_nonneg S b n p _),smul_eq_mul]
  have he (x : ℝ) : finiteModeCellDensity S b n p x*ψ x=(n:ℝ)*(ψ x* |finiteModeTail S b n x|^p) := by unfold finiteModeCellDensity; ring
  simp_rw [he]
  rw [integral_const_mul,intervalIntegral.integral_of_le (by linarith : r-δ≤r+δ),integral_Icc_eq_integral_Ioc]

theorem finiteModeCellMeasure_univ (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ) (hn : 2≤n)
    (hm : ∀ m∈S,0<m) (p r δ : ℝ) (hp : 0<p) (hδ : 0≤δ) :
    finiteModeCellMeasure S b n p r δ univ=
      ENNReal.ofReal ((n:ℝ)*(∫ x in r-δ..r+δ, |finiteModeTail S b n x|^p)) := by
  have hf := finiteModeCellDensity_integrable S b n hn hm p r δ hp hδ
  unfold finiteModeCellMeasure
  rw [if_pos hn,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall (finiteModeCellDensity_nonneg S b n p))]
  unfold finiteModeCellDensity
  rw [integral_const_mul,intervalIntegral.integral_of_le (by linarith : r-δ≤r+δ),integral_Icc_eq_integral_Ioc]

theorem finiteModeCellMeasure_finite (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ)
    (hm : ∀ m∈S,0<m) (p r δ : ℝ) (hp : 0<p) (hδ : 0≤δ) :
    IsFiniteMeasure (finiteModeCellMeasure S b n p r δ) := by
  refine ⟨?_⟩
  by_cases hn : 2≤n
  · rw [finiteModeCellMeasure_univ S b n hn hm p r δ hp hδ]
    exact ENNReal.ofReal_lt_top
  · unfold finiteModeCellMeasure
    simp [if_neg hn]

theorem finiteModeCellMeasure_distance_integrable (S : Finset ℕ) (b : ℕ→ℝ) (n : ℕ)
    (hm : ∀ m∈S,0<m) (p r δ : ℝ) (hp : 0<p) (hδ : 0≤δ) :
    Integrable (fun x=>|x-r|) (finiteModeCellMeasure S b n p r δ) := by
  let _ := finiteModeCellMeasure_finite S b n hm p r δ hp hδ
  apply (integrable_const δ).mono' (by fun_prop)
  by_cases hn : 2≤n
  · unfold finiteModeCellMeasure
    rw [if_pos hn]
    have hh : ∀ᵐ x ∂volume.restrict (Icc (r-δ) (r+δ)),x∈Icc (r-δ) (r+δ) :=
      ae_restrict_mem measurableSet_Icc
    have h := (withDensity_absolutelyContinuous (volume.restrict (Icc (r-δ) (r+δ))) (fun x=>ENNReal.ofReal (finiteModeCellDensity S b n p x))).ae_le hh
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs,abs_abs]
    exact abs_le.mpr (by constructor <;> linarith [hx.1,hx.2])
  · unfold finiteModeCellMeasure
    simp [if_neg hn]

/-- Cell source measure (mass scaled by n) and transport measure (n²).
The explicit cutoff for n<2 only affects finitely many progression terms. -/
def rationalCellSource (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ) (p δ : ℝ) (k : ℕ) : Measure ℝ :=
    finiteModeCellMeasure S b (Q*k+j) p (rationalCenter Q h) δ
def rationalCellTransport (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ) (p δ : ℝ) (k : ℕ) : Measure ℝ :=
    ((Q*k+j:ℕ):ℝ≥0∞) • rationalCellSource S b Q h j p δ k

theorem rationalCellTransport_integrable (S : Finset ℕ) (b : ℕ→ℝ) (Q h j k : ℕ)
    (hm : ∀ m∈S,0<m) (p δ : ℝ) (hp : 0<p) (hδ : 0≤δ) :
    Integrable (fun x=>|x-rationalCenter Q h|) (rationalCellTransport S b Q h j p δ k) := by
  unfold rationalCellTransport rationalCellSource
  exact (finiteModeCellMeasure_distance_integrable S b (Q*k+j) hm p (rationalCenter Q h) δ hp hδ).smul_measure (ENNReal.natCast_ne_top _)

theorem rationalCellSource_mass_correction (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (p δ : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ))) :
    Tendsto (fun k=>((Q*k+j:ℕ):ℝ)*((rationalCellSource S b Q h j p δ k).real univ-
      ∫ y,|finiteModeProfile S b Q h y|^p)) atTop
      (𝓝 (∫ y,(p* |finiteModeProfile S b Q h y|^(p-2)*finiteModeProfile S b Q h y)*finiteModeCorrection S b Q h j y)) := by
  apply (actual_finite_physicalMass_first_correction S b Q h j hQ hm p δ hp hδ hδ2 hsmall).congr'
  filter_upwards [tendsto_atTop.1 (progression_tendsto Q j hQ) 2] with k hk
  unfold rationalCellSource Measure.real
  rw [finiteModeCellMeasure_univ S b _ hk hm p _ _ (by linarith) hδ.le,ENNReal.toReal_ofReal (by
    apply mul_nonneg (Nat.cast_nonneg _)
    exact intervalIntegral.integral_nonneg (by linarith) (fun _ _=>by positivity))]

theorem rationalCellTransport_moment_tendsto (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (p δ : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ))) :
    Tendsto (fun k=>∫ x, |x-rationalCenter Q h| ∂rationalCellTransport S b Q h j p δ k) atTop
      (𝓝 (∫ y,|y| * |finiteModeProfile S b Q h y|^p)) := by
  apply (actual_finite_physicalMoment_tendsto S b Q h j hQ hm p δ hp hδ hδ2 hsmall none (by simp)).congr'
  filter_upwards [tendsto_atTop.1 (progression_tendsto Q j hQ) 2] with k hk
  unfold rationalCellTransport rationalCellSource
  rw [integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul,
    finiteModeCellMeasure_integral S b _ hk hm p _ δ (by linarith) hδ.le]
  unfold physicalMomentIntegrand
  ring

theorem rationalCellTransport_tail_tendsto (S : Finset ℕ) (b : ℕ→ℝ) (Q h j : ℕ)
    (hQ : 0<Q) (hm : ∀ m∈S,0<m) (p δ e : ℝ) (hp : 2<p) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (hsmall : ∀ m∈S,(m:ℝ)*δ≤1/(2*(Q:ℝ))) (he : 0<e) :
    Tendsto (fun k=>∫ x,(Metric.ball (rationalCenter Q h) e)ᶜ.indicator (fun y=>|y-rationalCenter Q h|) x
      ∂rationalCellTransport S b Q h j p δ k) atTop (𝓝 0) := by
  apply (actual_finite_physicalMoment_tendsto S b Q h j hQ hm p δ hp hδ hδ2 hsmall (some e) (by simpa using he)).congr'
  filter_upwards [tendsto_atTop.1 (progression_tendsto Q j hQ) 2] with k hk
  unfold rationalCellTransport rationalCellSource
  rw [integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul,
    finiteModeCellMeasure_integral S b _ hk hm p _ δ (by linarith) hδ.le]
  have he' : (∫ x in rationalCenter Q h-δ..rationalCenter Q h+δ,
      physicalMomentIntegrand S b (Q*k+j) p (rationalCenter Q h) (some e) x)=
      (∫ x in rationalCenter Q h-δ..rationalCenter Q h+δ,
        (Metric.ball (rationalCenter Q h) e)ᶜ.indicator (fun y=>|y-rationalCenter Q h|) x * |finiteModeTail S b (Q*k+j) x|^p) := by
    apply intervalIntegral.integral_congr
    intro x _
    unfold physicalMomentIntegrand
    dsimp only
    have hmem : x∈(Metric.ball (rationalCenter Q h) e)ᶜ ↔ |x-rationalCenter Q h|≥e := by simp [Metric.mem_ball,Real.dist_eq]
    by_cases hx : x∈(Metric.ball (rationalCenter Q h) e)ᶜ
    · rw [indicator_of_mem hx,if_pos (hmem.mp hx)]
    · rw [indicator_of_notMem hx,if_neg (fun h=>hx (hmem.mpr h)),zero_mul]
  rw [he']
  ring

#print axioms rationalCellSource_mass_correction
#print axioms rationalCellTransport_moment_tendsto
#print axioms rationalCellTransport_tail_tendsto
#print axioms rationalCellTransport_integrable
end SineResonance
