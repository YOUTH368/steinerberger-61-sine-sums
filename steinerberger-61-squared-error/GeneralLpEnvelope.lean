/- SPDX-License-Identifier: MIT -/
import GeneralLpLocalProfile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option warningAsError true
noncomputable section
open Filter MeasureTheory intervalIntegral
open scoped Topology ENNReal Interval
namespace SineSquareTail
open Stein61 Stein61Rate

/-- Integrable scalar power envelope for fixed p>1. Its value at zero is irrelevant. -/
def localLpEnvelope (p y : ℝ) : ℝ :=
  if |y| ≤ 1 then (logSinRateConst+2*p)^p * |y|^(-(1/2):ℝ) else |y|^(-p)

theorem localLpEnvelope_nonneg (p y : ℝ) (hp : 0 < p) : 0 ≤ localLpEnvelope p y := by
  have hconst : 0 ≤ logSinRateConst+2*p := by linarith [logSinRateConst_nonneg]
  unfold localLpEnvelope
  split_ifs <;> positivity

theorem localLpEnvelope_even (p : ℝ) : Function.Even (localLpEnvelope p) := by
  intro y
  simp [localLpEnvelope]

theorem localLpEnvelope_integrable (p : ℝ) (hp : 1 < p) : Integrable (localLpEnvelope p) := by
  let A : ℝ := (logSinRateConst+2*p)^p
  have h1 : IntegrableOn (fun x : ℝ => A*x^(-(1/2):ℝ)) (Set.Icc 0 1) volume := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ)≤1)).1
    exact (intervalIntegrable_rpow' (a:=0) (b:=1) (r:=-(1/2:ℝ)) (by norm_num)).const_mul A
  have h1' : IntegrableOn (localLpEnvelope p) (Set.Icc 0 1) volume := by
    apply h1.congr_fun _ measurableSet_Icc
    intro x hx
    unfold localLpEnvelope
    rw [abs_of_nonneg hx.1,if_pos hx.2]
  have h2 : IntegrableOn (fun x : ℝ => x^(-p)) (Set.Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have h2' : IntegrableOn (localLpEnvelope p) (Set.Ioi 1) volume := by
    apply h2.congr_fun _ measurableSet_Ioi
    intro x hx
    have hx0 : 0 ≤ x := le_trans (by norm_num) hx.le
    unfold localLpEnvelope
    rw [abs_of_nonneg hx0,if_neg (not_le_of_gt hx)]
  have hpos : IntegrableOn (localLpEnvelope p) (Set.Ici 0) volume := by
    have he : Set.Icc (0:ℝ) 1 ∪ Set.Ioi 1 = Set.Ici 0 := by
      ext x
      simp only [Set.mem_union,Set.mem_Icc,Set.mem_Ioi,Set.mem_Ici]
      constructor <;> intro h
      · rcases h with h|h <;> linarith
      · by_cases hx : x≤1
        · exact Or.inl ⟨h,hx⟩
        · exact Or.inr (lt_of_not_ge hx)
    rw [← he]
    exact h1'.union h2'
  have hneg := hpos.comp_neg
  rw [Set.neg_Ici,neg_zero] at hneg
  have hf : (fun x : ℝ => localLpEnvelope p (-x)) = localLpEnvelope p :=
    funext (localLpEnvelope_even p)
  rw [hf] at hneg
  rw [← integrableOn_univ, ← Set.Ici_union_Iic (a:=(0:ℝ))]
  exact hpos.union hneg

/-- Pointwise uniform bound for rescaled scalar tails whenever y/n lies in the half-cell. -/
theorem cosTailError_scaled_power_bound (n : ℕ) (hn : 0 < n) (p : ℝ) (hp : 0 < p)
    (y : ℝ) (hy : y ≠ 0) (hcell : |y|/(n:ℝ)≤1/2) :
    |cosTailError n (y/(n:ℝ))|^p ≤ localLpEnvelope p y := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hpos : 0 < |y|/(n:ℝ) := div_pos (abs_pos.mpr hy) hnR
  have he : cosTailError n (y/(n:ℝ))=cosTailError n (|y|/(n:ℝ)) := by
    rcases le_total 0 y with hy0|hy0
    · rw [abs_of_nonneg hy0]
    · rw [abs_of_nonpos hy0,neg_div,cosTailError_neg]
  have hgap : circleGap (|y|/(n:ℝ))=|y|/(n:ℝ) :=
    circleGap_eq_on_half hpos.le hcell
  have h := cosHarmonic_logSin_power_envelope n hn (|y|/(n:ℝ)) p (by rwa [hgap]) hp
  dsimp only at h
  rw [hgap,show (n:ℝ)*(|y|/(n:ℝ))=|y| by field_simp] at h
  rw [he]
  exact h

theorem cosTailErrorProfile_power_bound (p : ℝ) (hp : 0 < p) (y : ℝ) (hy : y ≠ 0) :
    |cosTailErrorProfile y|^p ≤ localLpEnvelope p y := by
  have hlim := (Real.continuousAt_rpow_const (|cosTailErrorProfile y|) p (Or.inr hp.le)).tendsto.comp
    (cosTailError_scaled_tendsto y hy).abs
  apply le_of_tendsto hlim
  have hd : Tendsto (fun n : ℕ => |y|/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hd.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)),eventually_ge_atTop (1:ℕ)] with n hn1 hn
  exact cosTailError_scaled_power_bound n hn p hp y hy hn1.le

theorem cosTailErrorProfile_measurable : Measurable cosTailErrorProfile := by
  have hj : Continuous (fun z : ℝ×ℝ =>
      ∫ s in (0:ℝ)..1, Real.sin ((2*Real.pi*z.1)*z.2*s)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ:=volume) (f:=fun z : ℝ×ℝ => fun s : ℝ => Real.sin ((2*Real.pi*z.1)*z.2*s))
    fun_prop
  have hc : Continuous (fun z : ℝ×ℝ => rescaledCosDiff (2*Real.pi*z.1) z.2) := by
    unfold rescaledCosDiff
    exact (by fun_prop : Continuous fun z : ℝ×ℝ => -(2*Real.pi*z.1)).mul hj
  have hc' : Continuous (fun y : ℝ => ∫ t in (0:ℝ)..1, rescaledCosDiff (2*Real.pi*y) t) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ:=volume) (f:=fun y t : ℝ => rescaledCosDiff (2*Real.pi*y) t)
    exact hc
  unfold cosTailErrorProfile
  exact (hc'.measurable.add measurable_const).add
    (Real.measurable_log.comp (by fun_prop : Measurable fun y : ℝ => 2*|Real.pi*y|))

theorem cosTailErrorProfile_integrable_power (p : ℝ) (hp : 1 < p) :
    Integrable (fun y : ℝ => |cosTailErrorProfile y|^p) := by
  apply (localLpEnvelope_integrable p hp).mono'
  · have hm := cosTailErrorProfile_measurable
    exact (by fun_prop : Measurable (fun y : ℝ => |cosTailErrorProfile y|^p)).aestronglyMeasurable
  · have hz : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hz] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact cosTailErrorProfile_power_bound p (by linarith) y hy

theorem cosTailErrorProfile_memLp (p : ℝ) (hp : 1 < p) :
    MemLp cosTailErrorProfile (ENNReal.ofReal p) volume := by
  refine ⟨cosTailErrorProfile_measurable.aestronglyMeasurable,?_⟩
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  have he (y : ℝ) : ‖cosTailErrorProfile y‖ₑ^p = ENNReal.ofReal (|cosTailErrorProfile y|^p) := by
    rw [Real.enorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (cosTailErrorProfile_integrable_power p hp)
    (Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg _) _)]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

#print axioms cosTailErrorProfile_power_bound
#print axioms cosTailErrorProfile_integrable_power
#print axioms cosTailErrorProfile_memLp
end SineSquareTail
