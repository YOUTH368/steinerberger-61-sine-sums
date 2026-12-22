/- SPDX-License-Identifier: MIT -/
import GeneralPKernelProfile
import GeneralLpEnvelope
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Topology intervalIntegral Set
open scoped ENNReal Interval
namespace SineGeneralP
open SineSquareTail

/-- Denominator-q atomic profile candidate for the actual microscopic scalar
tail of the sine sums (with its actual sign convention). -/
def actualDenominatorMass (p q : ℝ) : ℝ :=
  powerMass p (denomProfile q cosTailErrorProfile)

def actualLimitingMass (p : ℝ) : ℝ :=
  powerMass p (limitingKernelProfile cosTailErrorProfile)

theorem actual_denominator_mass_error {p q : ℝ} (hp : 1 < p) (hq : 1 ≤ q) :
    let C := ‖(cosTailErrorProfile_memLp p hp).toLp cosTailErrorProfile‖
    |actualDenominatorMass p q-actualLimitingMass p/q^(2*p+1)| ≤
      (p*((2*Real.pi/9)*C)^(p-1)*(Real.pi^3*C/270))/q^(2*p+3) :=
  kernel_denominator_mass_unscaled_error hp.le hq cosTailErrorProfile
    (cosTailErrorProfile_memLp p hp)

theorem actual_denominator_profiles_memLp {p q : ℝ} (hp : 1 < p) (hq : 1 ≤ q) :
    MemLp (denomProfile q cosTailErrorProfile) (ENNReal.ofReal p) volume ∧
    MemLp (limitingKernelProfile cosTailErrorProfile) (ENNReal.ofReal p) volume :=
  kernel_profiles_memLp hp.le hq cosTailErrorProfile (cosTailErrorProfile_memLp p hp)

theorem actual_kernel_log_upper {y : ℝ} (hy : 0 < y) :
    cosTailErrorProfile y ≤ Real.eulerMascheroniConstant + Real.log (2*Real.pi*y) := by
  unfold cosTailErrorProfile
  rw [abs_of_pos (mul_pos Real.pi_pos hy),show 2*(Real.pi*y)=2*Real.pi*y by ring]
  have h : (∫ t in (0:ℝ)..1, rescaledCosDiff (2*Real.pi*y) t) ≤ 0 := by
    have hle (t : ℝ) (ht : t ∈ Icc 0 1) : rescaledCosDiff (2*Real.pi*y) t ≤ 0 := by
      by_cases ht0 : t = 0
      · subst t; simp [rescaledCosDiff]
      · rw [rescaledCosDiff_eq_quotient _ _ ht0]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.cos_le_one _)) ht.1
    have hm := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
      ((rescaledCosDiff_cont (2*Real.pi*y)).intervalIntegrable _ _)
      (intervalIntegrable_const (μ:=volume) (c:=(0:ℝ))) hle
    simpa using hm
  linarith

private theorem leadCoeff_log_summable :
    Summable (fun k : ℕ => leadCoeff k * Real.log (2*Real.pi*((k:ℝ)+1))) := by
  have hs := Stein61Rate.summable_sineWeight_log.mul_left (4/Real.pi)
  have hp := Real.pi_pos
  have hlog (k : ℕ) : 0 ≤ Real.log (2*Real.pi*((k:ℝ)+1)) := by
    apply Real.log_nonneg
    have hm : (1:ℝ)≤(k:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpi := Real.pi_gt_three
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) hp.le]
  apply hs.of_nonneg_of_le (fun k => mul_nonneg (leadCoeff_nonneg k) (hlog k))
  intro k
  have he := (scaledCoeff_le_four_thirds (q := 1) (by norm_num) k).1
  have hh : scaledCoeff 1 k = (4/Real.pi)*Stein61Fourier.sineWeight k := by
    unfold scaledCoeff Stein61Fourier.sineWeight
    simp only [one_pow,one_mul]
    have hd : 0 < 4*((k:ℝ)+1)^2-1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    field_simp [Real.pi_ne_zero,hd.ne']
  rw [hh] at he
  calc
    _ ≤ ((4/Real.pi)*Stein61Fourier.sineWeight k)*Real.log (2*Real.pi*((k:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right he (hlog k)
    _ = _ := by ring

private theorem actual_limiting_series_summable {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ => leadCoeff k*cosTailErrorProfile (((k:ℝ)+1)*x)) := by
  apply leadCoeff_hasSum.summable.of_norm_bounded_eventually_nat
  have ht : Tendsto (fun k : ℕ => ((k:ℝ)+1)*x) atTop atTop := by
    simpa only [mul_comm] using
      (Filter.Tendsto.const_mul_atTop hx (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  filter_upwards [ht.eventually (eventually_gt_atTop (1:ℝ))] with k hk
  let y := ((k:ℝ)+1)*x
  have hy : 0 < y := by dsimp [y]; positivity
  have h := cosTailErrorProfile_power_bound 1 (by norm_num) y hy.ne'
  have hy1 : 1 < y := hk
  unfold localLpEnvelope at h
  rw [abs_of_pos hy,if_neg (not_le_of_gt hy1),Real.rpow_one,Real.rpow_neg_one] at h
  have hb : |cosTailErrorProfile y| ≤ 1 := by
    exact h.trans (inv_le_one_of_one_le₀ hy1.le)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (leadCoeff_nonneg k)]
  exact mul_le_of_le_one_right (leadCoeff_nonneg k) hb

def actualLeadLogMoment : ℝ :=
  ∑' k : ℕ, leadCoeff k*Real.log (2*Real.pi*((k:ℝ)+1))

theorem actual_limiting_kernel_log_upper {x : ℝ} (hx : 0 < x) :
    limitingKernelProfile cosTailErrorProfile x ≤
      (Real.log x+Real.eulerMascheroniConstant)*(Real.pi/6)+actualLeadLogMoment := by
  have hf := actual_limiting_series_summable hx
  let A := Real.log x+Real.eulerMascheroniConstant
  have hg : Summable (fun k : ℕ => A*leadCoeff k+leadCoeff k*Real.log (2*Real.pi*((k:ℝ)+1))) :=
    (leadCoeff_hasSum.summable.mul_left A).add leadCoeff_log_summable
  unfold limitingKernelProfile
  calc
    _ ≤ (∑' k : ℕ, (A*leadCoeff k+leadCoeff k*Real.log (2*Real.pi*((k:ℝ)+1)))) := by
      apply hf.tsum_le_tsum _ hg
      intro k
      have hy : 0 < ((k:ℝ)+1)*x := by positivity
      have h := actual_kernel_log_upper hy
      have he : Real.log (2*Real.pi*(((k:ℝ)+1)*x)) =
          Real.log (2*Real.pi*((k:ℝ)+1))+Real.log x := by
        rw [show 2*Real.pi*(((k:ℝ)+1)*x)=(2*Real.pi*((k:ℝ)+1))*x by ring]
        rw [Real.log_mul (by positivity : 2*Real.pi*((k:ℝ)+1) ≠ 0) hx.ne']
      rw [he] at h
      have hh := mul_le_mul_of_nonneg_left h (leadCoeff_nonneg k)
      dsimp [A]
      linarith
    _ = _ := by
      rw [(leadCoeff_hasSum.summable.mul_left A).tsum_add leadCoeff_log_summable,
        tsum_mul_left,leadCoeff_hasSum.tsum_eq]
      rfl

theorem actual_limiting_mass_pos {p : ℝ} (hp : 1 < p) :
    0 < actualLimitingMass p := by
  let A : ℝ := Real.pi/6
  let B := Real.eulerMascheroniConstant*A+actualLeadLogMoment
  have hA : 0 < A := by dsimp [A]; positivity
  let δ := Real.exp (-(|B|+1)/A)
  have hδ : 0 < δ := Real.exp_pos _
  have hneg (x : ℝ) (hx : x ∈ Ioo 0 δ) : limitingKernelProfile cosTailErrorProfile x < 0 := by
    have h := actual_limiting_kernel_log_upper hx.1
    have hl := Real.strictMonoOn_log hx.1 hδ hx.2
    change Real.log x < Real.log δ at hl
    dsimp [δ] at hl
    rw [Real.log_exp] at hl
    have hm := (lt_div_iff₀ hA).mp hl
    change limitingKernelProfile cosTailErrorProfile x ≤ (Real.log x+Real.eulerMascheroniConstant)*A+actualLeadLogMoment at h
    have he : (Real.log x+Real.eulerMascheroniConstant)*A+actualLeadLogMoment=Real.log x*A+B := by dsimp [B]; ring
    rw [he] at h
    linarith [le_abs_self B]
  have hp0 : 0 < p := by linarith
  have hmem := (actual_denominator_profiles_memLp hp (q:=1) (by norm_num)).2
  have hint := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le] at hint
  simp_rw [Real.norm_eq_abs] at hint
  unfold actualLimitingMass powerMass
  apply (integral_pos_iff_support_of_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _) hint).2
  have hsub : Ioo (0:ℝ) δ ⊆ Function.support (fun x => |limitingKernelProfile cosTailErrorProfile x|^p) := by
    intro x hx
    exact (Real.rpow_pos_of_pos (abs_pos.mpr (hneg x hx).ne) _).ne'
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Real.volume_Ioo,sub_zero]
  exact ENNReal.ofReal_pos.mpr hδ

/-- The denominator-q mass is positive for every q≥1, not merely asymptotically. -/
theorem actual_denominator_mass_pos {p q : ℝ} (hp : 1 < p) (hq : 1 ≤ q) :
    0 < actualDenominatorMass p q := by
  let a := scaledCoeff q
  have ha := (scaledCoeff_summable_bound hq).1
  have ha0 (k : ℕ) : 0 ≤ a k :=
    (leadCoeff_nonneg k).trans (scaledCoeff_le_four_thirds hq k).1
  let A := ∑' k, a k
  have hA : 0 < A := by
    have h := leadCoeff_hasSum.summable.tsum_le_tsum
      (fun k => (scaledCoeff_le_four_thirds hq k).1) ha
    rw [leadCoeff_hasSum.tsum_eq] at h
    exact (show 0 < Real.pi/6 by positivity).trans_le h
  let l (k : ℕ) := Real.log (2*Real.pi*((k:ℝ)+1))
  have hl0 (k : ℕ) : 0 ≤ l k := by
    apply Real.log_nonneg
    have hm : (1:ℝ)≤(k:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr hm) Real.pi_pos.le]
  have hal : Summable (fun k => a k*l k) := by
    apply (leadCoeff_log_summable.mul_left (4/3:ℝ)).of_nonneg_of_le
      (fun k => mul_nonneg (ha0 k) (hl0 k))
    intro k
    calc
      _ ≤ ((4/3)*leadCoeff k)*l k := mul_le_mul_of_nonneg_right
        (scaledCoeff_le_four_thirds hq k).2 (hl0 k)
      _ = _ := by dsimp [l]; ring
  let B := Real.eulerMascheroniConstant*A+(∑' k,a k*l k)
  have hbound {x : ℝ} (hx : 0 < x) :
      (∑' k : ℕ,a k*cosTailErrorProfile (((k:ℝ)+1)*x)) ≤ Real.log x*A+B := by
    have hf : Summable (fun k => a k*cosTailErrorProfile (((k:ℝ)+1)*x)) := by
      apply ha.of_norm_bounded_eventually_nat
      have ht : Tendsto (fun k : ℕ => ((k:ℝ)+1)*x) atTop atTop := by
        simpa only [mul_comm] using
          (Filter.Tendsto.const_mul_atTop hx (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
      filter_upwards [ht.eventually (eventually_gt_atTop (1:ℝ))] with k hk
      let y := ((k:ℝ)+1)*x
      have hy : 0 < y := by dsimp [y]; positivity
      have h := cosTailErrorProfile_power_bound 1 (by norm_num) y hy.ne'
      have hy1 : 1 < y := hk
      unfold localLpEnvelope at h
      rw [abs_of_pos hy,if_neg (not_le_of_gt hy1),Real.rpow_one,Real.rpow_neg_one] at h
      have hb : |cosTailErrorProfile y| ≤ 1 := h.trans (inv_le_one_of_one_le₀ hy1.le)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ha0 k)]
      exact mul_le_of_le_one_right (ha0 k) hb
    let c := Real.log x+Real.eulerMascheroniConstant
    have hg := (ha.mul_left c).add hal
    calc
      _ ≤ (∑' k : ℕ, (c*a k+a k*l k)) := by
        apply hf.tsum_le_tsum _ hg
        intro k
        have hy : 0 < ((k:ℝ)+1)*x := by positivity
        have h := actual_kernel_log_upper hy
        have he : Real.log (2*Real.pi*(((k:ℝ)+1)*x)) = l k+Real.log x := by
          dsimp [l]
          rw [show 2*Real.pi*(((k:ℝ)+1)*x)=(2*Real.pi*((k:ℝ)+1))*x by ring]
          rw [Real.log_mul (by positivity : 2*Real.pi*((k:ℝ)+1) ≠ 0) hx.ne']
        rw [he] at h
        have hh := mul_le_mul_of_nonneg_left h (ha0 k)
        dsimp [c]
        linarith
      _ = _ := by
        rw [(ha.mul_left c).tsum_add hal,tsum_mul_left]
        dsimp [c,B,A]
        ring
  let δ := Real.exp (-(|B|+1)/A)
  have hδ : 0 < δ := Real.exp_pos _
  have hq0 : 0 < q := by linarith
  have hneg (x : ℝ) (hx : x ∈ Ioo 0 (δ/q)) : denomProfile q cosTailErrorProfile x < 0 := by
    have hqx : 0 < q*x := mul_pos hq0 hx.1
    have hqxδ : q*x < δ := by
      have h := (lt_div_iff₀ hq0).mp hx.2
      linarith
    have hl := Real.strictMonoOn_log hqx hδ hqxδ
    change Real.log (q*x) < Real.log δ at hl
    dsimp [δ] at hl
    rw [Real.log_exp] at hl
    have hm := (lt_div_iff₀ hA).mp hl
    have hb := hbound hqx
    have he := denomProfile_scaled_pointwise hq0 cosTailErrorProfile (q*x)
    have hcancel : q⁻¹*(q*x)=x := by field_simp [hq0.ne']
    rw [hcancel] at he
    have hh : q^2*denomProfile q cosTailErrorProfile x < 0 := by
      change _ = ∑' k, a k*cosTailErrorProfile (((k:ℝ)+1)*(q*x)) at he
      rw [he]
      linarith [le_abs_self B]
    exact neg_of_mul_neg_right hh (sq_nonneg q)
  have hp0 : 0 < p := by linarith
  have hmem := (actual_denominator_profiles_memLp hp hq).1
  have hint := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le] at hint
  simp_rw [Real.norm_eq_abs] at hint
  unfold actualDenominatorMass powerMass
  apply (integral_pos_iff_support_of_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _) hint).2
  have hsub : Ioo (0:ℝ) (δ/q) ⊆ Function.support (fun x => |denomProfile q cosTailErrorProfile x|^p) := by
    intro x hx
    exact (Real.rpow_pos_of_pos (abs_pos.mpr (hneg x hx).ne) _).ne'
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Real.volume_Ioo,sub_zero]
  exact ENNReal.ofReal_pos.mpr (div_pos hδ hq0)

#print axioms actual_denominator_mass_pos
#print axioms actual_denominator_mass_error
#print axioms actual_denominator_profiles_memLp
#print axioms actual_kernel_log_upper
#print axioms actual_limiting_kernel_log_upper
#print axioms actual_limiting_mass_pos
end SineGeneralP
