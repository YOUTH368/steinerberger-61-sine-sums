/- SPDX-License-Identifier: MIT -/
import SharpSuperquadraticCellMass
import SharpSuperquadraticYoung
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- On a nearer internal a-grid cell, pull out the other tail using
the actual circular gap at this cell center. -/
theorem superquadratic_nearer_far_tail (n a b j : ℕ) (hn : 0<n)
    (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) (hj : 0<j) (hja : j<a)
    (x : ℝ) (hnear : |x-(j:ℝ)/(a:ℝ)|=circleGap ((a:ℝ)*x)/(a:ℝ))
    (hclosest : circleGap ((a:ℝ)*x)/(a:ℝ)≤circleGap ((b:ℝ)*x)/(b:ℝ)) :
    (n:ℝ)*|cosTailError n ((b:ℝ)*x)| ≤
      (circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))⁻¹ := by
  let d := circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ))
  let B := |cosTailError n ((b:ℝ)*x)|
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hd : 0<d := coprime_noncommon_positive_gap a b j ha hc hj hja
  have hgap : d≤2*circleGap ((b:ℝ)*x) :=
    pair_noncommon_center_gap a b j ha hb x hnear hclosest
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap hnR.le) (abs_nonneg (cosTailError n ((b:ℝ)*x)))
  have h' := cosTailError_times_gap_le n hn ((b:ℝ)*x)
  change (n:ℝ)*circleGap ((b:ℝ)*x)*B≤1/2 at h'
  change (n:ℝ)*d*B≤(n:ℝ)*(2*circleGap ((b:ℝ)*x))*B at h
  have hB : (n:ℝ)*d*B≤1 := by linarith
  rw [← one_div, le_div_iff₀ hd]
  change (n:ℝ)*B*d≤1
  nlinarith only [hB]

/-- High power on the physically nearer tail. -/
theorem superquadratic_near_high_pointwise (n a b j : ℕ) (hn : 0<n)
    (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) (hj : 0<j) (hja : j<a)
    (r x : ℝ) (hnear : |x-(j:ℝ)/(a:ℝ)|=circleGap ((a:ℝ)*x)/(a:ℝ))
    (hclosest : circleGap ((a:ℝ)*x)/(a:ℝ)≤circleGap ((b:ℝ)*x)/(b:ℝ)) :
    (n:ℝ)*pairTailPower n a r x*|cosTailError n ((b:ℝ)*x)|≤
      pairTailPower n a r x/(circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ))) := by
  have h := superquadratic_nearer_far_tail n a b j hn ha hb hc hj hja x hnear hclosest
  have hh := mul_le_mul_of_nonneg_left h (pairTailPower_nonneg n a r x)
  simpa only [mul_assoc,mul_left_comm,div_eq_mul_inv] using hh

/-- High power on the farther tail. Pull one factor, then use
localized Young at the nearer cell's frequency. -/
theorem superquadratic_near_low_pointwise (n a b j : ℕ) (hn : 0<n)
    (ha : 0<a) (hb : 0<b) (hc : b.Coprime a) (hj : 0<j) (hjb : j<b)
    (r x : ℝ) (hr : 1<r)
    (hnear : |x-(j:ℝ)/(b:ℝ)|=circleGap ((b:ℝ)*x)/(b:ℝ))
    (hclosest : circleGap ((b:ℝ)*x)/(b:ℝ)≤circleGap ((a:ℝ)*x)/(a:ℝ)) :
    (n:ℝ)*pairTailPower n a r x*|cosTailError n ((b:ℝ)*x)|≤
      (((b:ℝ)^(-1/r))*pairTailPower n a r x+
        (b:ℝ)^(1-1/r)*pairTailPower n b r x)/
        (circleGap ((a:ℝ)*(j:ℝ)/(b:ℝ))) := by
  let A := |cosTailError n ((a:ℝ)*x)|
  let B := |cosTailError n ((b:ℝ)*x)|
  let d := circleGap ((a:ℝ)*(j:ℝ)/(b:ℝ))
  have hA : 0≤A := abs_nonneg _
  have hB : 0≤B := abs_nonneg _
  have hd : 0<d := coprime_noncommon_positive_gap b a j hb hc hj hjb
  have hfar : (n:ℝ)*A≤d⁻¹ :=
    superquadratic_nearer_far_tail n b a j hn hb ha hc hj hjb x hnear hclosest
  have hy := SuperquadraticMixing.localized_young hA hB (Nat.cast_pos.mpr hb) hr
  have he : A^r=A*A^(r-1) := by
    rcases eq_or_lt_of_le hA with h|h
    · rw [←h,Real.zero_rpow (by linarith),zero_mul]
    · calc
        A^r=A^(1+(r-1):ℝ) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add h,Real.rpow_one]
  change (n:ℝ)*A^r*B≤( (b:ℝ)^(-1/r)*A^r + (b:ℝ)^(1-1/r)*B^r)/d
  calc
    _ = ((n:ℝ)*A)*(A^(r-1)*B) := by rw [he]; ring
    _ ≤ d⁻¹*(A^(r-1)*B) := mul_le_mul_of_nonneg_right hfar (by positivity)
    _ ≤ d⁻¹*((b:ℝ)^(-1/r)*A^r+(b:ℝ)^(1-1/r)*B^r) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd.le)
      exact hy
    _ = _ := by ring

#print axioms superquadratic_near_high_pointwise
#print axioms superquadratic_near_low_pointwise
end SineSquareTail
