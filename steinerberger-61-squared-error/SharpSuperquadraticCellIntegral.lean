/- SPDX-License-Identifier: MIT -/
import SharpSuperquadraticCellPointwise
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory Filter intervalIntegral
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier
def highPairDensity (n a b : ℕ) (r x : ℝ) : ℝ :=
  (n:ℝ)*pairTailPower n a r x*|cosTailError n ((b:ℝ)*x)|

theorem highPairDensity_nonneg (n a b : ℕ) (r x : ℝ) :
    0≤highPairDensity n a b r x := by
  unfold highPairDensity pairTailPower
  positivity

theorem highPairDensity_measurable (n a b : ℕ) (r : ℝ) :
    Measurable (highPairDensity n a b r) := by
  unfold highPairDensity pairTailPower cosTailError Stein61.cosHarmonic
  fun_prop

theorem pairTailPower_integrableOn_unit (n a : ℕ) (hn : 2≤n) (ha : 0<a)
    (r : ℝ) (hr : 0<r) :
    IntegrableOn (pairTailPower n a r) (Icc (0:ℝ) 1) volume :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
    (pairTailPower_intervalIntegrable n a hn ha r hr 0 1)

theorem pairTailPower_integral_Icc_unit (n a : ℕ) (hn : 2≤n) (ha : 0<a)
    (r : ℝ) (hr : 0<r) :
    (∫ x in Icc (0:ℝ) 1, pairTailPower n a r x)=pairTailMoment n r := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,
      pairTailPower_integral_unit n a hn ha r hr]

/-- Integrated asymmetric mixed density on a nearer high-power cell. -/
theorem superquadratic_near_high_integral (n a b j : ℕ) (hn : 2≤n)
    (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) (hj : 0<j) (hja : j<a)
    (r : ℝ) (hr : 0<r) (s : Set ℝ) (hs : MeasurableSet s)
    (hnear : ∀ x∈s,|x-(j:ℝ)/(a:ℝ)|=circleGap ((a:ℝ)*x)/(a:ℝ))
    (hclosest : ∀ x∈s,circleGap ((a:ℝ)*x)/(a:ℝ)≤circleGap ((b:ℝ)*x)/(b:ℝ)) :
    (∫ x in s,highPairDensity n a b r x)≤
      pairTailMoment n r/(a:ℝ)/(circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ))) := by
  let d := circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ))
  let H (x : ℝ) := pairTailPower n a r x/d
  have hd : 0<d := coprime_noncommon_positive_gap a b j ha hc hj hja
  have hsubset : s⊆nearestPairCell a j := fun x hx => nearestGrid_in_cell a j ha x (hnear x hx)
  have hHI : IntegrableOn H (nearestPairCell a j) volume :=
    (pairTailPower_integrableOn_cell n a j hn ha r hr).div_const _
  have hHs := hHI.mono_set hsubset
  have hbound : highPairDensity n a b r≤ᵐ[volume.restrict s] H := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact superquadratic_near_high_pointwise n a b j (by omega) ha hb hc hj hja r x (hnear x hx) (hclosest x hx)
  have hFI : IntegrableOn (highPairDensity n a b r) s volume := by
    apply hHs.mono' (highPairDensity_measurable n a b r).aestronglyMeasurable
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (highPairDensity_nonneg n a b r x)]
    exact hx
  refine (integral_mono_ae hFI hHs hbound).trans ?_
  refine (setIntegral_mono_set hHI
    (Eventually.of_forall fun x=>div_nonneg (pairTailPower_nonneg n a r x) hd.le)
    (Eventually.of_forall fun x hx=>hsubset hx)).trans_eq ?_
  unfold H
  rw [MeasureTheory.integral_div,pairTailPower_integral_cell n a j ha r]

/-- On a nearer low-power cell use the full-period mass for the high-power
tail and the local cell mass for the low-power tail. -/
theorem superquadratic_near_low_integral (n a b j : ℕ) (hn : 2≤n)
    (ha : 0<a) (hb : 0<b) (hc : b.Coprime a) (hj : 0<j) (hjb : j<b)
    (r : ℝ) (hr : 1<r) (s : Set ℝ) (hs : MeasurableSet s) (hunit : s⊆Icc (0:ℝ) 1)
    (hnear : ∀ x∈s,|x-(j:ℝ)/(b:ℝ)|=circleGap ((b:ℝ)*x)/(b:ℝ))
    (hclosest : ∀ x∈s,circleGap ((b:ℝ)*x)/(b:ℝ)≤circleGap ((a:ℝ)*x)/(a:ℝ)) :
    (∫ x in s,highPairDensity n a b r x)≤
      2*(b:ℝ)^(-1/r)*pairTailMoment n r/(circleGap ((a:ℝ)*(j:ℝ)/(b:ℝ))) := by
  let d := circleGap ((a:ℝ)*(j:ℝ)/(b:ℝ))
  let c := (b:ℝ)^(-1/r)
  let e := (b:ℝ)^(1-1/r)
  let H (x : ℝ) := (c*pairTailPower n a r x+e*pairTailPower n b r x)/d
  have hd : 0<d := coprime_noncommon_positive_gap b a j hb hc hj hjb
  have hc0 : 0≤c := by unfold c; positivity
  have he0 : 0≤e := by unfold e; positivity
  have hsubset : s⊆nearestPairCell b j := fun x hx => nearestGrid_in_cell b j hb x (hnear x hx)
  have hA := pairTailPower_integrableOn_unit n a hn ha r (by linarith)
  have hB := pairTailPower_integrableOn_cell n b j hn hb r (by linarith)
  have hAs := hA.mono_set hunit
  have hBs := hB.mono_set hsubset
  have hHs : IntegrableOn H s volume := ((hAs.const_mul c).add (hBs.const_mul e)).div_const d
  have hbound : highPairDensity n a b r≤ᵐ[volume.restrict s] H := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact superquadratic_near_low_pointwise n a b j (by omega) ha hb hc hj hjb r x hr (hnear x hx) (hclosest x hx)
  have hFI : IntegrableOn (highPairDensity n a b r) s volume := by
    apply hHs.mono' (highPairDensity_measurable n a b r).aestronglyMeasurable
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (highPairDensity_nonneg n a b r x)]
    exact hx
  have hAint : (∫ x in s,pairTailPower n a r x)≤pairTailMoment n r := by
    refine (setIntegral_mono_set hA
      (Eventually.of_forall fun x=>pairTailPower_nonneg n a r x)
      (Eventually.of_forall fun x hx=>hunit hx)).trans_eq ?_
    exact pairTailPower_integral_Icc_unit n a hn ha r (by linarith)
  have hBint : (∫ x in s,pairTailPower n b r x)≤pairTailMoment n r/(b:ℝ) := by
    refine (setIntegral_mono_set hB
      (Eventually.of_forall fun x=>pairTailPower_nonneg n b r x)
      (Eventually.of_forall fun x hx=>hsubset hx)).trans_eq ?_
    exact pairTailPower_integral_cell n b j hb r
  refine (integral_mono_ae hFI hHs hbound).trans ?_
  unfold H
  rw [MeasureTheory.integral_div,integral_add (hAs.const_mul _) (hBs.const_mul _),MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul]
  refine (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hAint hc0)
    (mul_le_mul_of_nonneg_left hBint he0)) hd.le).trans_eq ?_
  have hbR : 0<(b:ℝ) := by exact_mod_cast hb
  have hec : e/(b:ℝ)=c := by
    unfold e c
    calc
      _ = (b:ℝ)^(1-1/r)/(b:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_sub hbR,show 1-1/r-1= -1/r by ring]
  have heq : e * (pairTailMoment n r/(b:ℝ))=c*pairTailMoment n r := by
    rw [← hec]; ring
  rw [heq]
  unfold c
  ring

#print axioms superquadratic_near_high_integral
#print axioms superquadratic_near_low_integral
end SineSquareTail
