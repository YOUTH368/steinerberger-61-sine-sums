/- SPDX-License-Identifier: MIT -/
import SharpActualRationalProfiles
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

/-- Exact transport of a periodic actual selected-rational group integral
onto its scaled real-line profile. The profile vanishes beyond the
half fundamental interval. -/
theorem sharpRationalGroup_integral_transport (n : ℕ) (hn : 0<n) (M : Finset ℕ)
    (w : ℕ→ℝ) (r : RationalCyclePoint) (hM : ∀ a∈M,0<a)
    (p : ℝ) (hp : 0<p) (ψ : ℝ→ℝ) (hper : Function.Periodic ψ 1) :
    (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|sharpGroupValue n M w (Int.fract (rationalCycleReal r)) x|^p)=
      ∫ y,ψ (rationalCycleReal r+y/(n:ℝ))*|sharpRationalLift n M w r.1.den y|^p := by
  let R := rationalCycleReal r
  let F (x : ℝ) := ψ x*|sharpGroupValue n M w (Int.fract R) x|^p
  let H (y : ℝ) := ψ (R+y/(n:ℝ))*|sharpRationalLift n M w r.1.den y|^p
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hF : Function.Periodic F 1 := by
    intro x
    unfold F
    rw [hper x,sharpGroupValue_periodic n M w (Int.fract R) hM x]
  have hshift : (∫ x in (0:ℝ)..1,F x)=∫ x in R-1/2..R+1/2,F x := by
    have h := hF.intervalIntegral_add_eq 0 (R-1/2)
    rw [zero_add,show R-1/2+1=R+1/2 by ring] at h
    exact h
  change (n:ℝ)*(∫ x in (0:ℝ)..1,F x)=∫ y,H y
  rw [hshift]
  have he : (∫ y in (-(n:ℝ)/2)..((n:ℝ)/2),F (R+y/(n:ℝ)))=
      (n:ℝ)*(∫ x in R-1/2..R+1/2,F x) := by
    calc
      _ = ∫ y in (-(n:ℝ)/2)..((n:ℝ)/2),(fun z=>F (R+z)) ((n:ℝ)⁻¹*y) := by
        apply intervalIntegral.integral_congr
        intro y hy
        change F (R+y/(n:ℝ))=F (R+(n:ℝ)⁻¹*y)
        congr 1
        ring
      _ = (n:ℝ)*(∫ z in (-(1:ℝ)/2)..(1/2),F (R+z)) := by
        rw [intervalIntegral.integral_comp_mul_left (fun z=>F (R+z)) (inv_ne_zero hnR.ne'),
          inv_inv,smul_eq_mul]
        congr 2 <;> field_simp [hnR.ne']
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_left]
        congr 2; ring
  rw [←he]
  rw [intervalIntegral.integral_of_le (by linarith : -(n:ℝ)/2≤(n:ℝ)/2)]
  have hlocal : (∫ y in Ioc (-(n:ℝ)/2) ((n:ℝ)/2),F (R+y/(n:ℝ)))=
      ∫ y in Ioc (-(n:ℝ)/2) ((n:ℝ)/2),H y := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono Measure.restrict_le_self (sharpRationalLift_ae_actual n hn M w r hM)] with y hy hy'
    have hB : |y|≤(n:ℝ)/2 := abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
    unfold F H R
    rw [hy' hB]
  rw [hlocal]
  rw [←integral_Icc_eq_integral_Ioc]
  rw [←integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy : y∈Icc (-(n:ℝ)/2) ((n:ℝ)/2)
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    have hfar : (n:ℝ)/2< |y| := by
      apply lt_of_not_ge
      intro hh
      exact hy ⟨by linarith [(abs_le.mp hh).1],(abs_le.mp hh).2⟩
    unfold H
    rw [sharpRationalLift_zero_exterior n M w r.1.den hM y hfar,abs_zero,Real.zero_rpow hp.ne',mul_zero]

#print axioms sharpRationalGroup_integral_transport
end SineSquareTail
