/- SPDX-License-Identifier: MIT -/
/- Source extraction of previously verified public AdaptiveActualLocalTest.lean midpoint sections at commit 64cd9ee086786150844a0c9e123ac3f5866c0407; namespace isolated to avoid duplicate declarations. -/
import GeneralLpLocalProfile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped Interval BigOperators

namespace SuperquadraticMidpointCell

/-- Mean of the cosine on the centered unit cell (no division by the frequency). -/
def cellAverage (A : ℝ) : ℝ :=
  ∫ x in (-(1/2:ℝ))..(1/2), Real.cos (A*x)

private theorem centered_sin_integral (A : ℝ) :
    (∫ x in (-(1/2:ℝ))..(1/2), Real.sin (A*x)) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-(1/2:ℝ))) (b := (1/2:ℝ))
    (fun x => Real.sin (A*x))
  simp only [mul_neg, Real.sin_neg, intervalIntegral.integral_neg, neg_neg] at h
  linarith

theorem cosine_cell_integral (A k : ℝ) :
    (∫ x in (-(1/2:ℝ))..(1/2), Real.cos (A*(k+x))) =
      Real.cos (A*k)*cellAverage A := by
  simp_rw [mul_add, Real.cos_add]
  have h1 : Continuous (fun x : ℝ => Real.cos (A*k)*Real.cos (A*x)) := by fun_prop
  have h2 : Continuous (fun x : ℝ => Real.sin (A*k)*Real.sin (A*x)) := by fun_prop
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    centered_sin_integral, mul_zero, sub_zero, cellAverage]

/-- Compare the weighted oscillatory cell with its midpoint-frequency average.
The constant-gap reciprocal estimate gives a summable error in the cell centers. -/
theorem reciprocal_cosine_cell_error (A k : ℝ) (hk : 1/2 < k) :
    |(∫ x in (-(1/2:ℝ))..(1/2), Real.cos (A*(k+x))/(k+x)) -
      (Real.cos (A*k)/k)*cellAverage A| ≤ 1/(2*k*(k-1/2)) := by
  have hk0 : 0 < k := by linarith
  have hpos : ∀ x ∈ Icc (-(1/2:ℝ)) (1/2), 0 < k+x := by
    intro x hx
    linarith [hx.1]
  have hc : Continuous (fun x : ℝ => Real.cos (A*(k+x))) := by fun_prop
  have hd : Continuous (fun x : ℝ => k+x) := by fun_prop
  have hi1 : IntervalIntegrable (fun x : ℝ => Real.cos (A*(k+x))/(k+x)) volume
      (-(1/2:ℝ)) (1/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact hc.continuousOn.div hd.continuousOn (fun x hx => (hpos x hx).ne')
  have hcd : Continuous (fun x : ℝ => Real.cos (A*(k+x))/k) := by fun_prop
  have hi2 : IntervalIntegrable (fun x : ℝ => Real.cos (A*(k+x))/k) volume
      (-(1/2:ℝ)) (1/2) := hcd.intervalIntegrable _ _
  have he : (∫ x in (-(1/2:ℝ))..(1/2), Real.cos (A*(k+x))/k) =
      (Real.cos (A*k)/k)*cellAverage A := by
    rw [intervalIntegral.integral_div, cosine_cell_integral]
    ring
  rw [← he, ← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 1/(2*k*(k-1/2))) ?_).trans_eq ?_
  · intro x hx
    rw [uIoc_of_le (by norm_num)] at hx
    have hx' : x ∈ Icc (-(1/2:ℝ)) (1/2) := ⟨hx.1.le,hx.2⟩
    have hden : 0 < k+x := hpos x hx'
    have hsub : 0 < k-1/2 := by linarith
    have hmono : k*(k-1/2) ≤ (k+x)*k := by
      nlinarith [mul_nonneg hk0.le (show 0 ≤ x+1/2 by linarith [hx.1])]
    rw [Real.norm_eq_abs, show Real.cos (A*(k+x))/(k+x) - Real.cos (A*(k+x))/k =
      Real.cos (A*(k+x)) * (-x/((k+x)*k)) by (field_simp [hk0.ne',hden.ne']; ring),
      abs_mul, abs_div, abs_neg, abs_of_pos (mul_pos hden hk0)]
    have hxabs : |x| ≤ 1/2 := abs_le.mpr ⟨hx.1.le,hx.2⟩
    calc
      _ ≤ 1*((1/2)/((k+x)*k)) :=
        mul_le_mul (Real.abs_cos_le_one _) (div_le_div_of_nonneg_right hxabs (by positivity))
          (by positivity) (by norm_num)
      _ ≤ 1*((1/2)/(k*(k-1/2))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num)
           (mul_pos hk0 hsub) hmono) (by norm_num)
      _ = _ := by field_simp [hk0.ne',hsub.ne']
  · norm_num

theorem shifted_reciprocal_cosine_cell_error (A k : ℝ) (hk : 1/2 < k) :
    |(∫ x in k-1/2..k+1/2, Real.cos (A*x)/x) -
      (Real.cos (A*k)/k)*cellAverage A| ≤ 1/(2*k*(k-1/2)) := by
  have h := intervalIntegral.integral_comp_add_left (a := (-(1/2:ℝ))) (b := (1/2:ℝ))
    (fun x => Real.cos (A*x)/x) k
  rw [← sub_eq_add_neg] at h
  rw [← h]
  exact reciprocal_cosine_cell_error A k hk

private theorem weighted_cosine_intervalIntegrable (A a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => Real.cos (A*x)/x) volume a b := by
  have hc : Continuous (fun x : ℝ => Real.cos (A*x)) := by fun_prop
  exact ContinuousOn.intervalIntegrable_of_Icc hab
    (hc.continuousOn.div continuous_id.continuousOn (fun x hx => (ha.trans_le hx.1).ne'))

/-- Sum the signed midpoint-cell errors over any finite run of adjacent cells.
The reciprocal bound is telescoped, leaving O(1/n) uniformly in the frequency. -/
theorem finite_cosine_midpoint_error (A n : ℝ) (hn : 0<n) (j : ℕ) :
    |(∫ x in n+1/2..n+(j:ℝ)+1/2, Real.cos (A*x)/x) -
      (∑ i ∈ Finset.range j, Real.cos (A*(n+(i:ℝ)+1))/(n+(i:ℝ)+1))*cellAverage A|
      ≤ (1/n-1/(n+(j:ℝ)))/2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    let r : ℝ := n+(j:ℝ)
    have hr : 0<r := by dsimp [r]; positivity
    have hk : (1:ℝ)/2<r+1 := by linarith
    have hv : n+1/2≤r+1/2 := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have htail : r+1/2≤r+1+1/2 := by linarith
    have hcell := shifted_reciprocal_cosine_cell_error A (r+1) hk
    have heq : r+1-1/2=r+1/2 := by ring
    rw [heq] at hcell
    have hquarter : 1/(2*(r+1)*(r+1/2))≤(1/r-1/(r+1))/2 := by
      calc
        _ ≤ 1/(2*(r+1)*r) := by
          apply one_div_le_one_div_of_le (by positivity)
          have hh := mul_le_mul_of_nonneg_left (show r≤r+1/2 by linarith)
            (show 0≤2*(r+1) by positivity)
          exact hh
        _ = _ := by field_simp [hr.ne',show r+1≠0 by positivity]; ring
    have hs := (intervalIntegral.integral_add_adjacent_intervals
      (weighted_cosine_intervalIntegrable A (n+1/2) (r+1/2) (by positivity) hv)
      (weighted_cosine_intervalIntegrable A (r+1/2) (r+1+1/2) (by positivity) htail)).symm
    rw [Nat.cast_succ, Finset.sum_range_succ, ← add_assoc n (j:ℝ) 1]
    change |(∫ x in n+1/2..r+1+1/2, Real.cos (A*x)/x) -
      ((∑ i ∈ Finset.range j, Real.cos (A*(n+(i:ℝ)+1))/(n+(i:ℝ)+1))+
        Real.cos (A*(r+1))/(r+1))*cellAverage A| ≤ (1/n-1/(r+1))/2
    rw [hs, add_mul]
    let P := ∫ x in n+1/2..r+1/2, Real.cos (A*x)/x
    let Q := ∫ x in r+1/2..r+1+1/2, Real.cos (A*x)/x
    let S := (∑ i ∈ Finset.range j, Real.cos (A*(n+(i:ℝ)+1))/(n+(i:ℝ)+1))*cellAverage A
    let U := (Real.cos (A*(r+1))/(r+1))*cellAverage A
    change |P+Q-(S+U)|≤_
    change |P-S|≤(1/n-1/r)/2 at ih
    change |Q-U|≤_ at hcell
    rw [show P+Q-(S+U)=(P-S)+(Q-U) by ring]
    calc
      _ ≤ |P-S|+|Q-U| := abs_add_le _ _
      _ ≤ (1/n-1/r)/2+(1/r-1/(r+1))/2 := add_le_add ih (hcell.trans hquarter)
      _ = _ := by ring

theorem cellAverage_sub_one_abs_bound (A : ℝ) :
    |1-cellAverage A|≤A^2/24 := by
  have hab : (-(1/2:ℝ))≤(1/2:ℝ) := by norm_num
  have hc : Continuous (fun x : ℝ => Real.cos (A*x)) := by fun_prop
  have hd : Continuous (fun x : ℝ => 1-Real.cos (A*x)) := by fun_prop
  have hp : Continuous (fun x : ℝ => (A^2/2)*x^2) := by fun_prop
  have he : 1-cellAverage A =
      ∫ x in (-(1/2:ℝ))..(1/2), 1-Real.cos (A*x) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),cellAverage]
    norm_num
  rw [he, abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall hab
    (fun x => sub_nonneg.mpr (Real.cos_le_one _)))]
  refine (intervalIntegral.integral_mono_on hab (hd.intervalIntegrable _ _)
    (hp.intervalIntegrable _ _) (fun x _ => ?_)).trans_eq ?_
  · have h := Real.one_sub_sq_div_two_le_cos (x := A*x)
    nlinarith only [h]
  · rw [intervalIntegral.integral_const_mul, integral_pow]
    ring

open Filter in
/-- Pass the signed midpoint comparison to existing series/integral limits. -/
theorem cosine_midpoint_limit_error (A n T I : ℝ) (hn : 0<n)
    (hT : Tendsto (fun j : ℕ => ∑ i ∈ Finset.range j,
      Real.cos (A*(n+(i:ℝ)+1))/(n+(i:ℝ)+1)) atTop (nhds T))
    (hI : Tendsto (fun j : ℕ => ∫ x in n+1/2..n+(j:ℝ)+1/2, Real.cos (A*x)/x)
      atTop (nhds I)) :
    |I-T|≤1/(2*n)+(A^2/24)*|T| := by
  have hv := (hI.sub (hT.mul_const (cellAverage A))).abs
  have hlim : |I-T*cellAverage A| ≤ 1/(2*n) := by
    apply le_of_tendsto hv
    apply Eventually.of_forall
    intro j
    refine (finite_cosine_midpoint_error A n hn j).trans ?_
    have hp : 0≤1/(n+(j:ℝ)) := by positivity
    rw [show 1/(2*n)=(1/n)/2 by ring]
    linarith
  have hmul := mul_le_mul_of_nonneg_right (cellAverage_sub_one_abs_bound A) (abs_nonneg T)
  calc
    _ = |(I-T*cellAverage A)+(cellAverage A-1)*T| := by congr 1; ring
    _ ≤ |I-T*cellAverage A|+|(cellAverage A-1)*T| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_sub_comm (cellAverage A) 1]
      exact add_le_add hlim hmul

theorem cosine_short_initial_error (A n : ℝ) (hn : 0<n) :
    |∫ x in n..n+1/2, Real.cos (A*x)/x| ≤ 1/(2*n) := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1/n) ?_).trans_eq ?_
  · intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    have hxp : 0<x := hn.trans hx.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hxp]
    exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hxp.le).trans
      (one_div_le_one_div_of_le hn hx.1.le)
  · rw [show n+1/2-n=(1:ℝ)/2 by ring,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    ring

open Filter in
/-- Complete deterministic midpoint error after two signed limits are supplied.
The integral is started at n, and the discrete tail starts at n+1. -/
theorem cosine_tail_limit_error (A n T I : ℝ) (hn : 0<n)
    (hT : Tendsto (fun j : ℕ => ∑ i ∈ Finset.range j,
      Real.cos (A*(n+(i:ℝ)+1))/(n+(i:ℝ)+1)) atTop (nhds T))
    (hI : Tendsto (fun j : ℕ => ∫ x in n..n+(j:ℝ)+1/2, Real.cos (A*x)/x)
      atTop (nhds I)) :
    |I-T|≤1/n+(A^2/24)*|T| := by
  let U : ℝ := ∫ x in n..n+1/2, Real.cos (A*x)/x
  have h' := hI.sub_const U
  have hshift : Tendsto (fun j : ℕ => ∫ x in n+1/2..n+(j:ℝ)+1/2, Real.cos (A*x)/x)
      atTop (nhds (I-U)) := by
    apply h'.congr'
    apply Eventually.of_forall
    intro j
    change (∫ x in n..n+(j:ℝ)+1/2, Real.cos (A*x)/x)-U = _
    have h01 : n≤n+1/2 := by linarith
    have h12 : n+1/2≤n+(j:ℝ)+1/2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (weighted_cosine_intervalIntegrable A n (n+1/2) hn h01)
      (weighted_cosine_intervalIntegrable A (n+1/2) (n+(j:ℝ)+1/2) (by positivity) h12)]
    change U + (∫ x in n+1/2..n+(j:ℝ)+1/2, Real.cos (A*x)/x) - U = _
    ring
  have hctrl := cosine_midpoint_limit_error A n T (I-U) hn hT hshift
  have hU : |U|≤1/(2*n) := cosine_short_initial_error A n hn
  calc
    _ = |(I-U-T)+U| := by congr 1; ring
    _ ≤ |I-U-T|+|U| := abs_add_le _ _
    _ ≤ (1/(2*n)+(A^2/24)*|T|)+1/(2*n) := add_le_add hctrl hU
    _ = _ := by ring

open Filter in
/-- Frequency form with the classical absolute bound for the signed harmonic tail. -/
theorem cosine_tail_limit_error_frequency (t n T I : ℝ) (hn : 0<n)
    (ht : t≠0) (ht' : |t|≤1/2) (hb : |T|≤1/(2* |t| * n))
    (hT : Tendsto (fun j : ℕ => ∑ i ∈ Finset.range j,
      Real.cos ((2*Real.pi*t)*(n+(i:ℝ)+1))/(n+(i:ℝ)+1)) atTop (nhds T))
    (hI : Tendsto (fun j : ℕ => ∫ x in n..n+(j:ℝ)+1/2,
      Real.cos ((2*Real.pi*t)*x)/x) atTop (nhds I)) :
    |I-T|≤(1+Real.pi^2/24)/n := by
  have h := cosine_tail_limit_error (2*Real.pi*t) n T I hn hT hI
  have ht0 : 0 < |t| := abs_pos.mpr ht
  refine h.trans ?_
  calc
    _ ≤ 1/n+((2*Real.pi*t)^2/24)*(1/(2* |t| * n)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = 1/n+(Real.pi^2/(12*n))* |t| := by
      rw [show (2*Real.pi*t)^2=(2*Real.pi* |t|)^2 by simp only [mul_pow, sq_abs] ]
      field_simp [hn.ne', ht0.ne'] ; ring
    _ ≤ 1/n+(Real.pi^2/(12*n))*(1/2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ht' (by positivity))
    _ = _ := by ring

#print axioms cosine_tail_limit_error_frequency

#print axioms cosine_short_initial_error
#print axioms cosine_tail_limit_error

#print axioms cellAverage_sub_one_abs_bound
#print axioms cosine_midpoint_limit_error

#print axioms shifted_reciprocal_cosine_cell_error
#print axioms finite_cosine_midpoint_error

#print axioms cosine_cell_integral
#print axioms reciprocal_cosine_cell_error
end SuperquadraticMidpointCell

/- SPDX-License-Identifier: MIT -/



set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval
namespace SuperquadraticMidpointActual
open Stein61 Stein61Rate SineSquareTail Stein61Fourier

/-- Absolutely integrable remainder of the integration-by-parts formula
for the otherwise conditionally convergent cosine tail. -/
def cosineTailRemainder (A x : ℝ) : ℝ := (x^2)⁻¹*(Real.sin (A*x)/A)

def cosineImproperFromOne (A : ℝ) : ℝ :=
  -(Real.sin A/A)+(∫ x in Ioi (1:ℝ),cosineTailRemainder A x)

theorem cosineTailRemainder_integrableOn (A : ℝ) :
    IntegrableOn (cosineTailRemainder A) (Ioi (1:ℝ)) volume := by
  have hI : IntegrableOn (fun x : ℝ => x^(-2:ℝ)) (Ioi (1:ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  apply (hI.const_mul |A⁻¹|).mono'
  · exact (by unfold cosineTailRemainder;fun_prop : Measurable (cosineTailRemainder A)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0<x := zero_lt_one.trans hx
    rw [Real.norm_eq_abs,cosineTailRemainder,abs_mul,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
      div_eq_mul_inv,abs_mul,Real.rpow_neg hx0.le,Real.rpow_two]
    calc
      _ ≤ (x^2)⁻¹*(1*|A⁻¹|) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (A*x)) (abs_nonneg _)) (by positivity)
      _ = _ := by ring

/-- Finite integration by parts, including the boundary at 1. -/
theorem cosine_integral_from_one_parts (A b : ℝ) (hA : A≠0) (hb : 1≤b) :
    (∫ x in (1:ℝ)..b,Real.cos (A*x)/x)=
      b⁻¹*(Real.sin (A*b)/A)-Real.sin A/A+
      (∫ x in (1:ℝ)..b,cosineTailRemainder A x) := by
  have hpos : ∀ x∈uIcc (1:ℝ) b,0<x := by
    intro x hx
    rw [uIcc_of_le hb] at hx
    exact zero_lt_one.trans_le hx.1
  have hu : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc (1:ℝ) b) :=
    continuousOn_id.inv₀ (fun x hx => (hpos x hx).ne')
  have hv : Continuous (fun x : ℝ => Real.sin (A*x)/A) := by fun_prop
  have huu (x : ℝ) (hx : x∈Ioo (min (1:ℝ) b) (max (1:ℝ) b)) :
      HasDerivAt (fun x : ℝ => x⁻¹) (-(x^2)⁻¹) x :=
    hasDerivAt_inv (hpos x (Ioo_subset_Icc_self hx)).ne'
  have hvv (x : ℝ) (_hx : x∈Ioo (min (1:ℝ) b) (max (1:ℝ) b)) :
      HasDerivAt (fun x : ℝ => Real.sin (A*x)/A) (Real.cos (A*x)) x := by
    have h := ((Real.hasDerivAt_sin (A*x)).comp x ((hasDerivAt_id x).const_mul A)).div_const A
    simpa [Function.comp_def,hA] using h
  have hu' : IntervalIntegrable (fun x : ℝ => -(x^2)⁻¹) volume 1 b := by
    apply ContinuousOn.intervalIntegrable
    exact ((continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero 2 (hpos x hx).ne')).neg
  have hv' : IntervalIntegrable (fun x : ℝ => Real.cos (A*x)) volume 1 b :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (A*x))).intervalIntegrable _ _
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv.continuousOn huu hvv hu' hv'
  have hL : (fun x : ℝ => x⁻¹*Real.cos (A*x))=(fun x => Real.cos (A*x)/x) := by
    funext x
    ring
  have hR : (fun x : ℝ => -(x^2)⁻¹*(Real.sin (A*x)/A))=
      (fun x => -(cosineTailRemainder A x)) := by
    funext x
    unfold cosineTailRemainder
    ring
  rw [hL,hR,intervalIntegral.integral_neg,inv_one,one_mul,mul_one] at h
  linarith

/-- The signed improper cosine integral exists, proved using the
absolutely integrable remainder rather than assuming absolute convergence. -/
theorem cosine_integral_from_one_tendsto (A : ℝ) (hA : A≠0) :
    Tendsto (fun b : ℝ => ∫ x in (1:ℝ)..b,Real.cos (A*x)/x) atTop (𝓝 (cosineImproperFromOne A)) := by
  have hb : Tendsto (fun b : ℝ => b⁻¹*(Real.sin (A*b)/A)) atTop (𝓝 0) := by
    have hh : Tendsto (fun b : ℝ => b⁻¹*|A⁻¹|) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 0)).mul_const |A⁻¹|)
    apply squeeze_zero_norm' _ hh
    filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (inv_nonneg.mpr (by linarith : 0≤b)),div_eq_mul_inv,abs_mul]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (A*b)) (abs_nonneg (A⁻¹:ℝ)))
      (by positivity)
  have hR := intervalIntegral_tendsto_integral_Ioi (1:ℝ) (cosineTailRemainder_integrableOn A) tendsto_id
  have h := (hb.sub_const (Real.sin A/A)).add hR
  apply (show Tendsto (fun b : ℝ => b⁻¹*(Real.sin (A*b)/A)-Real.sin A/A+
      (∫ x in (1:ℝ)..b,cosineTailRemainder A x)) atTop (𝓝 (cosineImproperFromOne A)) by
    simpa [cosineImproperFromOne] using h).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
  exact (cosine_integral_from_one_parts A b hA hb).symm

/-- Scaling of the finite oscillatory integral. -/
theorem cosine_tail_integral_scale (z n b : ℝ) (hn : 0<n) :
    (∫ x in n..b,Real.cos ((2*Real.pi*(z/n))*x)/x)=
    (∫ x in (1:ℝ)..b/n,Real.cos ((2*Real.pi*z)*x)/x) := by
  have h := intervalIntegral.integral_comp_div (f:=fun x : ℝ => Real.cos ((2*Real.pi*z)*x)/x)
    (a:=n) (b:=b) (c:=n) hn.ne'
  rw [div_self hn.ne'] at h
  have he (x : ℝ) : Real.cos ((2*Real.pi*z)*(x/n))/(x/n)=
      n*(Real.cos ((2*Real.pi*(z/n))*x)/x) := by
    rw [show (2*Real.pi*z)*(x/n)=(2*Real.pi*(z/n))*x by ring]
    rw [div_div_eq_mul_div]
    ring
  simp_rw [he,intervalIntegral.integral_const_mul,smul_eq_mul] at h
  exact mul_left_cancel₀ hn.ne' h

/-- Harmonic tail partial sums tend to minus the actual log-sine error. -/
theorem cosine_discrete_tail_signed_tendsto (n : ℕ) (t : ℝ) (ht : t≠0) (ht1 : |t|≤1/2) :
    Tendsto (fun j : ℕ => ∑ i∈Finset.range j,
      Real.cos ((2*Real.pi*t)*((n:ℝ)+(i:ℝ)+1))/((n:ℝ)+(i:ℝ)+1))
      atTop (𝓝 (-cosTailError n t)) := by
  have ht0 : 0< |t| := abs_pos.mpr ht
  have hcos (k : ℕ) : cosHarmonic k t=cosHarmonic k |t| := by
    unfold cosHarmonic
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,show 2*Real.pi*(-t)*((i+1:ℕ):ℝ)=-(2*Real.pi*t*((i+1:ℕ):ℝ)) by ring,Real.cos_neg]
  have hs : |Real.sin (Real.pi*t)|=Real.sin (Real.pi*|t|) := by
    have hpos : 0≤Real.sin (Real.pi*|t|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h] at hpos ⊢
      exact abs_of_nonneg hpos
    · rw [abs_of_nonpos h] at hpos ⊢
      rw [mul_neg,Real.sin_neg] at hpos ⊢
      exact abs_of_nonpos (by linarith)
  have hshift : Tendsto (fun j : ℕ => n+j) atTop atTop := by
    exact tendsto_atTop.2 (fun k => by filter_upwards [eventually_ge_atTop k] with j hj;omega)
  have h := ((cosHarmonic_log_limit |t| ht0 ht1).comp hshift).sub_const (cosHarmonic n t)
  have htarg : -Real.log (2*Real.sin (Real.pi*|t|))-cosHarmonic n t = -cosTailError n t := by
    unfold cosTailError
    rw [hs]
    ring
  rw [htarg] at h
  apply h.congr
  intro j
  change cosHarmonic (n+j) |t|-cosHarmonic n t=_
  rw [← hcos (n+j),cosHarmonic,Finset.sum_range_add,cosHarmonic,add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem cosine_discrete_tail_bound (n : ℕ) (hn : 0<n) (t : ℝ) (ht : t≠0) (ht1 : |t|≤1/2) :
    |-cosTailError n t|≤1/(2*|t| *(n:ℝ)) := by
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have ht0 := abs_pos.mpr ht
  have he : cosTailError n t=cosTailError n |t| := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,cosTailError_neg]
  have hb := cosHarmonic_logSin_far n |t| ht0 ht1
  have hs : 0≤Real.sin (Real.pi*|t|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [abs_neg,he,cosTailError,abs_of_nonneg hs]
  exact hb.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (by push_cast;linarith : (n:ℝ)≤((n+1:ℕ):ℝ)) (by positivity)))

/-- Signed midpoint estimate with the actual improper cosine integral,
uniform throughout the nonzero half-cell. -/
theorem cosine_midpoint_signed_improper_error (n : ℕ) (hn : 0<n) (y : ℝ) (hy : y≠0)
    (hcell : |y|/(n:ℝ)≤1/2) :
    |cosineImproperFromOne (2*Real.pi*y)+cosTailError n (y/(n:ℝ))|≤(1+Real.pi^2/24)/(n:ℝ) := by
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  let t := y/(n:ℝ)
  have ht : t≠0 := div_ne_zero hy hn0.ne'
  have ht1 : |t|≤1/2 := by dsimp [t];rwa [abs_div,abs_of_pos hn0]
  have hA : 2*Real.pi*y≠0 := mul_ne_zero (by positivity : (2*Real.pi:ℝ)≠0) hy
  have hcast : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun j : ℕ => ((n:ℝ)+(j:ℝ)+1/2)/(n:ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hcast.eventually (eventually_ge_atTop (b*(n:ℝ)))] with j hj
    apply (le_div_iff₀ hn0).2
    linarith
  have hI := (cosine_integral_from_one_tendsto (2*Real.pi*y) hA).comp htop
  have hI' : Tendsto (fun j : ℕ => ∫ x in (n:ℝ)..(n:ℝ)+(j:ℝ)+1/2,Real.cos ((2*Real.pi*t)*x)/x)
      atTop (𝓝 (cosineImproperFromOne (2*Real.pi*y))) := by
    apply hI.congr
    intro j
    exact (cosine_tail_integral_scale y (n:ℝ) ((n:ℝ)+(j:ℝ)+1/2) hn0).symm
  have h := SuperquadraticMidpointCell.cosine_tail_limit_error_frequency t (n:ℝ) (-cosTailError n t)
    (cosineImproperFromOne (2*Real.pi*y)) hn0 ht ht1
    (cosine_discrete_tail_bound n hn t ht ht1) (cosine_discrete_tail_signed_tendsto n t ht ht1) hI'
  simpa only [sub_neg_eq_add,t] using h

/-- Signed identification of the microscopic kernel and uniform midpoint
comparison, not merely a pointwise limit. -/
theorem cosineImproperFromOne_eq_neg_profile (y : ℝ) (hy : y≠0) :
    cosineImproperFromOne (2*Real.pi*y)= -cosTailErrorProfile y := by
  let A := cosineImproperFromOne (2*Real.pi*y)
  have h := (cosTailError_scaled_tendsto y hy).const_add A
  have hlim : Tendsto (fun n : ℕ => (1+Real.pi^2/24)/(n:ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (1+Real.pi^2/24)
    rw [mul_zero] at h
    simpa only [div_eq_mul_inv,Function.comp_apply] using h
  have hydiv : Tendsto (fun n : ℕ => |y|/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hzero : Tendsto (fun n : ℕ => A+cosTailError n (y/(n:ℝ))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [hydiv.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)),eventually_ge_atTop (1:ℕ)] with n hcell hn
    simpa [Real.norm_eq_abs,A] using cosine_midpoint_signed_improper_error n (by omega) y hy hcell.le
  have he := tendsto_nhds_unique h hzero
  change A+cosTailErrorProfile y=0 at he
  linarith

theorem cosineTailError_uniform_midpoint (n : ℕ) (hn : 0<n) (y : ℝ) (hy : y≠0)
    (hcell : |y|/(n:ℝ)≤1/2) :
    |cosTailError n (y/(n:ℝ))-cosTailErrorProfile y|≤(1+Real.pi^2/24)/(n:ℝ) := by
  have h := cosine_midpoint_signed_improper_error n hn y hy hcell
  rw [cosineImproperFromOne_eq_neg_profile y hy] at h
  simpa only [sub_eq_add_neg,add_comm] using h

#print axioms cosine_integral_from_one_tendsto
#print axioms cosine_discrete_tail_signed_tendsto
#print axioms cosine_midpoint_signed_improper_error
#print axioms cosineImproperFromOne_eq_neg_profile
#print axioms cosineTailError_uniform_midpoint
end SuperquadraticMidpointActual
