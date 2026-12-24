/- SPDX-License-Identifier: MIT -/
import OneModeSharpMidpointLimit
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval BigOperators
namespace SingleModeSuperquadratic
open SuperquadraticMidpointActual Stein61 Stein61Rate SineSquareTail

def initialHalfCell (n : ℕ) (y : ℝ) : ℝ :=
  ∫ x in (n:ℝ)..(n:ℝ)+1/2, Real.cos ((2*Real.pi*y/(n:ℝ))*x)/x

/-- Exact actual micro-tail correction after subtracting the tiny initial
half-cell. For fixed nonzero microscopic coordinate y it is O(1/n)
after multiplication by n. -/
theorem actual_scalar_correction_remainder (n : ℕ) (hn : 0<n) (y : ℝ) (hy : y≠0)
    (hcell : |y|/(n:ℝ)≤1/2) :
    |(n:ℝ)*(cosTailError n (y/(n:ℝ))-cosTailErrorProfile y)-(n:ℝ)*initialHalfCell n y|
      ≤ (|2*Real.pi*y|/4+1/2+(2*Real.pi*y)^2/(48* |y|))/(n:ℝ) := by
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  let t := y/(n:ℝ)
  let A := 2*Real.pi*y
  have ht : t≠0 := div_ne_zero hy hn0.ne'
  have ht1 : |t|≤1/2 := by dsimp [t];rwa [abs_div,abs_of_pos hn0]
  have hA : 2*Real.pi*y≠0 := mul_ne_zero (by positivity : (2*Real.pi:ℝ)≠0) hy
  have hcast : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun j : ℕ => ((n:ℝ)+(j:ℝ)+1/2)/(n:ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun b=>?_
    filter_upwards [hcast.eventually (eventually_ge_atTop (b*(n:ℝ)))] with j hj
    apply (le_div_iff₀ hn0).2
    linarith
  have hI := (cosine_integral_from_one_tendsto (2*Real.pi*y) hA).comp htop
  have hI' : Tendsto (fun j : ℕ => ∫ x in (n:ℝ)..(n:ℝ)+(j:ℝ)+1/2,Real.cos ((2*Real.pi*t)*x)/x)
      atTop (𝓝 (cosineImproperFromOne (2*Real.pi*y))) := by
    apply hI.congr
    intro j
    exact (cosine_tail_integral_scale y (n:ℝ) ((n:ℝ)+(j:ℝ)+1/2) hn0).symm
  have h := improved_cosine_tail_minus_initial_error (2*Real.pi*t) (n:ℝ)
    (-cosTailError n t) (cosineImproperFromOne (2*Real.pi*y)) hn1
    (cosine_discrete_tail_signed_tendsto n t ht ht1) hI'
  rw [cosineImproperFromOne_eq_neg_profile y hy] at h
  have he : 2*Real.pi*t=A/(n:ℝ) := by unfold A t;ring
  rw [he,abs_div,abs_of_pos hn0] at h
  have hT := cosine_discrete_tail_bound n hn t ht ht1
  have hy0 : 0< |y| := abs_pos.mpr hy
  have heT : 1/(2* |t| *(n:ℝ))=1/(2* |y|) := by
    unfold t
    rw [abs_div,abs_of_pos hn0]
    field_simp [hn0.ne',hy0.ne']
  rw [heT] at hT
  have hI0 : (∫ x in (n:ℝ)..(n:ℝ)+1/2,Real.cos ((A/(n:ℝ))*x)/x)=initialHalfCell n y := rfl
  rw [hI0] at h
  have hh : |cosTailError n t-cosTailErrorProfile y-initialHalfCell n y|≤
      (|A|/(n:ℝ)/4+1/(2*(n:ℝ)))/(n:ℝ)+((A/(n:ℝ))^2/24)* |-cosTailError n t| := by
    rw [show cosTailError n t-cosTailErrorProfile y-initialHalfCell n y=
      -cosTailErrorProfile y- (-cosTailError n t)-initialHalfCell n y by ring]
    exact h
  calc
    _ = (n:ℝ)* |cosTailError n t-cosTailErrorProfile y-initialHalfCell n y| := by
      change |(n:ℝ)*(cosTailError n t-cosTailErrorProfile y)-(n:ℝ)*initialHalfCell n y|=_
      rw [←mul_sub,abs_mul,abs_of_pos hn0]
    _ ≤ (n:ℝ)*((|A|/(n:ℝ)/4+1/(2*(n:ℝ)))/(n:ℝ)+((A/(n:ℝ))^2/24)* |-cosTailError n t|) :=
      mul_le_mul_of_nonneg_left hh hn0.le
    _ ≤ (n:ℝ)*((|A|/(n:ℝ)/4+1/(2*(n:ℝ)))/(n:ℝ)+((A/(n:ℝ))^2/24)*(1/(2* |y|))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hT (show 0≤(A/(n:ℝ))^2/24 by positivity))) hn0.le
    _ = _ := by unfold A;field_simp [hn0.ne',hy0.ne'];ring

#print axioms actual_scalar_correction_remainder
end SingleModeSuperquadratic
