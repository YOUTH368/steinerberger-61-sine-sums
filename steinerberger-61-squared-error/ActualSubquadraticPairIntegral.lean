/- SPDX-License-Identifier: MIT -/
import ActualSubquadraticPairPointwise
import ReciprocalCellIntegral
import SharpPairIntegratedJoined
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory Filter
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- Sharp reciprocal-power integral on a full nearest-grid cell. -/
theorem nearestPairCell_reciprocal_power_integrable (a j : ℕ) (ha : 0<a)
    (r : ℝ) (hr1 : r<1) :
    IntegrableOn (fun x : ℝ => |(a:ℝ)*x-(j:ℝ)|^(-r)) (nearestPairCell a j) volume := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  rw [nearestPairCell_eq_Icc,
    show (j:ℝ)/(a:ℝ)-1/(2*(a:ℝ))=((j:ℝ)-1/2)/(a:ℝ) by field_simp [haR.ne'],
    show (j:ℝ)/(a:ℝ)+1/(2*(a:ℝ))=((j:ℝ)+1/2)/(a:ℝ) by field_simp [haR.ne']]
  exact SharpGrouping.reciprocal_scaled_cell_integrable r (a:ℝ) (j:ℝ) (1/2) hr1 haR

theorem nearestPairCell_reciprocal_power_integral (a j : ℕ) (ha : 0<a)
    (r : ℝ) (hr1 : r<1) :
    (∫ x in nearestPairCell a j, |(a:ℝ)*x-(j:ℝ)|^(-r))=
      2*(1/2:ℝ)^(1-r)/((a:ℝ)*(1-r)) := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  rw [nearestPairCell_eq_Icc,
    show (j:ℝ)/(a:ℝ)-1/(2*(a:ℝ))=((j:ℝ)-1/2)/(a:ℝ) by field_simp [haR.ne'],
    show (j:ℝ)/(a:ℝ)+1/(2*(a:ℝ))=((j:ℝ)+1/2)/(a:ℝ) by field_simp [haR.ne']]
  exact SharpGrouping.reciprocal_scaled_cell_integral r (a:ℝ) (j:ℝ) (1/2) hr1 haR (by norm_num)

/-- Actual integrated product on any measurable subset of a specified
noncommon and nearer a-grid cell. The point at its exact center is null. -/
theorem subquadratic_noncommon_cell_integral_le (n a b j : ℕ)
    (hn : 0<n) (ha : 0<a) (hb : 0<b) (hc : a.Coprime b)
    (hj : 0<j) (hja : j<a) (r : ℝ) (hr : 0<r) (hr1 : r<1)
    (s : Set ℝ) (hs : MeasurableSet s)
    (hnear : ∀ x∈s,|x-(j:ℝ)/(a:ℝ)|=circleGap ((a:ℝ)*x)/(a:ℝ))
    (hclosest : ∀ x∈s,circleGap ((a:ℝ)*x)/(a:ℝ)≤ circleGap ((b:ℝ)*x)/(b:ℝ)) :
    (∫ x in s,(n:ℝ)*(|cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)|)^r)≤
      (n:ℝ)^(1-2*r)*(circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))^(-r)*
        (2*(1/2:ℝ)^(1-r)/((a:ℝ)*(1-r))) := by
  let d := circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ))
  let C := (n:ℝ)^(1-2*r)*d^(-r)
  let F (x : ℝ) := (n:ℝ)*(|cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)|)^r
  let H (x : ℝ) := C* |(a:ℝ)*x-(j:ℝ)|^(-r)
  have hC : 0≤ C := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg (circleGap_bounds _).1 _)
  have hsubset : s⊆nearestPairCell a j := fun x hx => nearestGrid_in_cell a j ha x (hnear x hx)
  have hHI : IntegrableOn H (nearestPairCell a j) volume :=
    (nearestPairCell_reciprocal_power_integrable a j ha r hr1).const_mul C
  have hHs : IntegrableOn H s volume := hHI.mono_set hsubset
  have hzero : ∀ᵐ x : ℝ ∂volume,x≠(j:ℝ)/(a:ℝ) := by rw [ae_iff];simp
  have hbound : F≤ᵐ[volume.restrict s] H := by
    filter_upwards [ae_restrict_mem hs,ae_mono Measure.restrict_le_self hzero] with x hx hx0
    have h := subquadratic_noncommon_pointwise n a b j hn ha hb hc hj hja r hr x hx0 (hnear x hx) (hclosest x hx)
    exact h.trans_eq (by unfold H C d;ring)
  have hmeas : Measurable F := by
    unfold F cosTailError Stein61.cosHarmonic
    fun_prop
  have hFI : IntegrableOn F s volume := by
    apply hHs.mono' hmeas.aestronglyMeasurable
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold F;positivity)]
    exact hx
  have h := integral_mono_ae hFI hHs hbound
  refine h.trans ?_
  refine (setIntegral_mono_set hHI
    (Eventually.of_forall fun x => mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _))
    (Eventually.of_forall fun x hx => hsubset hx)).trans_eq ?_
  unfold H C d
  rw [integral_const_mul,nearestPairCell_reciprocal_power_integral a j ha r hr1]

#print axioms nearestPairCell_reciprocal_power_integral
#print axioms subquadratic_noncommon_cell_integral_le
end SineSquareTail
