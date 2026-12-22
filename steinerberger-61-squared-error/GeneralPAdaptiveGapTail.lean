/- SPDX-License-Identifier: MIT -/
import GeneralLpLocalProfile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.Floor
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Interval
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Global

/-- Scalar gap power, zero below the exterior cutoff. -/
def adaptiveGapTail (κ p x : ℝ) : ℝ :=
  if κ≤ circleGap x then (circleGap x)^(-p) else 0

theorem adaptiveGapTail_nonneg (κ p x : ℝ) : 0≤ adaptiveGapTail κ p x := by
  unfold adaptiveGapTail
  split_ifs
  · exact Real.rpow_nonneg (circleGap_bounds _).1 _
  · norm_num

theorem adaptiveGapTail_le (κ p x : ℝ) (hκ : 0<κ) (hp : 0<p) :
    adaptiveGapTail κ p x≤κ^(-p) := by
  unfold adaptiveGapTail
  split_ifs with h
  · exact Real.rpow_le_rpow_of_nonpos hκ h (by linarith)
  · exact Real.rpow_nonneg hκ.le _

theorem adaptiveGapTail_measurable (κ p : ℝ) : Measurable (adaptiveGapTail κ p) := by
  have hg : Measurable circleGap := by
    unfold circleGap
    have hfract : Measurable (Int.fract : ℝ→ℝ) := measurable_fract
    exact hfract.min (measurable_const.sub hfract)
  unfold adaptiveGapTail
  apply Measurable.ite (measurableSet_le measurable_const hg)
  · fun_prop
  · exact measurable_const

theorem adaptiveGapTail_periodic (κ p : ℝ) : Function.Periodic (adaptiveGapTail κ p) 1 := by
  intro x
  have h : circleGap (x+1)= circleGap x := by
    unfold circleGap
    rw [show x+1=x+(1:ℕ) by norm_num,Int.fract_add_natCast]
  unfold adaptiveGapTail
  rw [h]

theorem adaptiveGapTail_integrableOn_Icc (κ p a b : ℝ) (hκ : 0<κ) (hp : 0<p) :
    IntegrableOn (adaptiveGapTail κ p) (Icc a b) volume := by
  have hC : IntegrableOn (fun _ : ℝ => κ^(-p)) (Icc a b) volume :=
    integrableOn_const (by simp [Real.volume_Icc])
  apply hC.mono' (adaptiveGapTail_measurable κ p).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (adaptiveGapTail_nonneg κ p x)]
  exact adaptiveGapTail_le κ p x hκ hp

theorem adaptiveGapTail_intervalIntegrable (κ p a b : ℝ) (hκ : 0<κ) (hp : 0<p) :
    IntervalIntegrable (adaptiveGapTail κ p) volume a b := by
  rw [intervalIntegrable_iff']
  exact adaptiveGapTail_integrableOn_Icc κ p _ _ hκ hp

theorem adaptiveGapTail_reflect (κ p x : ℝ) (hx : x∈Icc (0:ℝ) (1/2)) :
    adaptiveGapTail κ p (1-x)=adaptiveGapTail κ p x := by
  have h : circleGap (1-x)= circleGap x := by
    by_cases hx0 : x=0
    · subst x
      norm_num [circleGap]
    · have hp : 0<x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      rw [circleGap_eq_on_half hx.1 hx.2]
      unfold circleGap
      rw [Int.fract_eq_self.mpr ⟨by linarith [hx.2],by linarith⟩,
        show 1-(1-x)=x by ring,min_eq_right (by linarith [hx.2])]
  unfold adaptiveGapTail
  rw [h]

/-- A harmless factor 2^(p-1) from extending the half-cell integral to the
half-cutoff tail. This avoids any endpoint atom convention. -/
theorem adaptiveGapTail_half_integral_le (κ p : ℝ) (hκ : 0<κ) (hp : 1<p) :
    (∫ x in (0:ℝ)..(1/2),adaptiveGapTail κ p x)≤(κ/2)^(1-p)/(p-1) := by
  let U := Ioi (κ/2)
  let f := fun x : ℝ => x^(-p)
  have hI : IntegrableOn f U volume := integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)
  have hF : Integrable (U.indicator f) := (integrable_indicator_iff measurableSet_Ioi).2 hI
  have hF0 : ∀ x,0≤U.indicator f x := by
    intro x
    by_cases hx : x∈U
    · rw [indicator_of_mem hx]
      have hx' : κ/2<x := hx
      exact Real.rpow_nonneg (by linarith) _
    · rw [indicator_of_notMem hx]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2)]
  have hcmp : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) (1/2)),adaptiveGapTail κ p x≤U.indicator f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hgap := circleGap_eq_on_half hx.1.le hx.2
    unfold adaptiveGapTail
    rw [hgap]
    split_ifs with hxκ
    · have hmem : x∈U := by change κ/2<x;linarith
      rw [indicator_of_mem hmem]
    · exact hF0 x
  calc
    _ ≤ ∫ x in Ioc (0:ℝ) (1/2),U.indicator f x :=
      integral_mono_ae ((adaptiveGapTail_integrableOn_Icc κ p 0 (1/2) hκ (by linarith)).mono_set Ioc_subset_Icc_self)
        hF.integrableOn hcmp
    _ ≤ ∫ x,U.indicator f x := setIntegral_le_integral hF (Eventually.of_forall hF0)
    _ = _ := by
      rw [integral_indicator measurableSet_Ioi]
      dsimp [U,f]
      rw [integral_Ioi_rpow_of_lt (by linarith : -p< -1) (by positivity : 0<κ/2)]
      rw [show -p+1=1-p by ring]
      field_simp [show p-1≠0 by linarith,show 1-p≠0 by linarith]
      ring

theorem adaptiveGapTail_unit_integral_le (κ p : ℝ) (hκ : 0<κ) (hp : 1<p) :
    (∫ x in (0:ℝ)..1,adaptiveGapTail κ p x)≤2*(κ/2)^(1-p)/(p-1) := by
  have h1 := adaptiveGapTail_half_integral_le κ p hκ hp
  have hreflect : (∫ x in (1/2:ℝ)..1,adaptiveGapTail κ p x)=
      ∫ x in (0:ℝ)..(1/2),adaptiveGapTail κ p x := by
    have h := intervalIntegral.integral_comp_sub_left (f:=adaptiveGapTail κ p)
      (a:=(0:ℝ)) (b:=(1/2:ℝ)) 1
    rw [show (1:ℝ)-1/2=1/2 by norm_num,sub_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1/2)] at hx
    exact adaptiveGapTail_reflect κ p x hx
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (adaptiveGapTail_intervalIntegrable κ p 0 (1/2) hκ (by linarith))
    (adaptiveGapTail_intervalIntegrable κ p (1/2) 1 hκ (by linarith)),hreflect]
  calc
    _ ≤ 2*((κ/2)^(1-p)/(p-1)) := by linarith
    _ = _ := by ring

/-- Integer dilation and shifting of the unit interval preserve the
scalar gap-tail test integral. -/
theorem adaptiveGapTail_dilation_period (κ p a : ℝ) (k : ℕ) (hk : 0<k) (hκ : 0<κ) (hp : 0<p) :
    (∫ x in a..a+1,adaptiveGapTail κ p ((k:ℝ)*x))=
      ∫ x in (0:ℝ)..1,adaptiveGapTail κ p x := by
  have hk0 : 0<(k:ℝ) := by exact_mod_cast hk
  let F := adaptiveGapTail κ p
  have hper := adaptiveGapTail_periodic κ p
  have hi (u v : ℝ) : IntervalIntegrable F volume u v := adaptiveGapTail_intervalIntegrable κ p u v hκ hp
  change (∫ x in a..a+1,F ((k:ℝ)*x))=∫ x in (0:ℝ)..1,F x
  rw [intervalIntegral.integral_comp_mul_left F hk0.ne']
  rw [show (k:ℝ)*(a+1)=(k:ℝ)*a+(k:ℤ)•(1:ℝ) by rw [zsmul_eq_mul,Int.cast_natCast,mul_one];ring]
  rw [hper.intervalIntegral_add_zsmul_eq (k:ℤ) ((k:ℝ)*a) hi]
  rw [hper.intervalIntegral_add_eq ((k:ℝ)*a) 0,zero_add]
  simp only [zsmul_eq_mul,Int.cast_natCast,smul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ hk0.ne',one_mul]

#print axioms adaptiveGapTail_measurable
#print axioms adaptiveGapTail_periodic
#print axioms adaptiveGapTail_unit_integral_le
#print axioms adaptiveGapTail_dilation_period
end SineSquareTail
