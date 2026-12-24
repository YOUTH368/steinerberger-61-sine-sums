/- SPDX-License-Identifier: MIT -/
import CriticalOscillatoryAC
import Mathlib.Analysis.Calculus.Deriv.Basic
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped Interval NNReal
namespace CriticalOriginalConstant

/-- Product amplitude derivative bound even at a nondifferentiability point
of the Lipschitz factor, provided the smooth factor is nonzero. -/
theorem amplitude_deriv_bound
    (h q : ℝ→ℝ) (x q' : ℝ) (L : ℝ≥0)
    (hl : LipschitzWith L h) (hq : HasDerivAt q q' x) (hnz : q x≠0) :
    |deriv (fun y=>h y*q y) x| ≤ (L:ℝ)*|q x|+|h x| * |q'| := by
  by_cases hd : DifferentiableAt ℝ h x
  · change |deriv (h*q) x| ≤ _
    rw [(hd.hasDerivAt.mul hq).deriv]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul,abs_mul]
      have h := norm_deriv_le_of_lipschitz hl (x₀:=x)
      rw [Real.norm_eq_abs] at h
      exact add_le_add (mul_le_mul_of_nonneg_right h (abs_nonneg _)) le_rfl)
  · have hnd : ¬DifferentiableAt ℝ (fun y=>h y*q y) x := by
      intro ht
      have hy := ht.div hq.differentiableAt hnz
      apply hd
      refine hy.congr_of_eventuallyEq ?_
      filter_upwards [hq.continuousAt.eventually_ne hnz] with y hy
      exact (mul_div_cancel_right₀ _ hy).symm
    rw [deriv_zero_of_not_differentiableAt hnd,abs_zero]
    positivity

/-- The two types of singular-cell amplitudes h*q (one or two resonances)
satisfy the critical inverse-distance and inverse-square derivative bounds.
Here degree=0 is a bounded test near a single root, degree=1 is a test
vanishing linearly at a common root. -/
theorem critical_amplitude_product
    (h q dq : ℝ→ℝ) (a b C D : ℝ) (L : ℝ≥0) (degree : ℕ)
    (hdeg : degree≤1) (ha : 0<a) (hab : a≤b) (hb : b≤1)
    (hC : 0≤C) (hD : 0≤D)
    (hl : LipschitzWith L h)
    (hqSmooth : ContDiffOn ℝ 1 q (Icc a b))
    (hq : ∀ x∈Icc a b, HasDerivAt q (dq x) x)
    (hqNZ : ∀ x∈Icc a b, q x≠0)
    (hh : ∀ x∈Icc a b, |h x|≤C*x^degree)
    (hqb : ∀ x∈Icc a b, |q x|≤D/x^(degree+1))
    (hdqb : ∀ x∈Icc a b, |dq x|≤D/x^(degree+2)) :
    AbsolutelyContinuousOnInterval (fun y=>h y*q y) a b ∧
    (∀ x∈Icc a b, |h x*q x|≤((C+(L:ℝ))*D)/x) ∧
    (∀ x∈Icc a b, |deriv (fun y=>h y*q y) x|≤((C+(L:ℝ))*D)/x^2) := by
  have hAC : AbsolutelyContinuousOnInterval h a b :=
    hl.lipschitzOnWith.absolutelyContinuousOnInterval
  have hqAC : AbsolutelyContinuousOnInterval q a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rwa [uIcc_of_le hab]
  refine ⟨hAC.fun_mul hqAC,?_,?_⟩
  · intro x hx
    have hx0 : 0<x := ha.trans_le hx.1
    rw [abs_mul]
    have hh1 := hh x hx
    have hq1 := hqb x hx
    have h1 := mul_le_mul hh1 hq1 (abs_nonneg _) (by positivity)
    calc
      _ ≤ (C*x^degree)*(D/x^(degree+1)) := h1
      _ = C*D/x := by rw [pow_succ];field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hx0.le
        exact mul_le_mul_of_nonneg_right (by linarith [NNReal.coe_nonneg L]) hD
  · intro x hx
    have hx0 : 0<x := ha.trans_le hx.1
    have hx1 : x≤1 := hx.2.trans hb
    have hb0 := amplitude_deriv_bound h q x (dq x) L hl (hq x hx) (hqNZ x hx)
    refine hb0.trans ?_
    have hq1 := hqb x hx
    have hh1 := hh x hx
    have hdq1 := hdqb x hx
    calc
      _ ≤ (L:ℝ)*(D/x^(degree+1))+(C*x^degree)*(D/x^(degree+2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hq1 (NNReal.coe_nonneg L))
          (mul_le_mul hh1 hdq1 (abs_nonneg _) (by positivity))
      _ ≤ _ := by
        have hc : degree=0 ∨ degree=1 := by omega
        rcases hc with rfl|rfl
        · simp only [pow_zero,mul_one,pow_one,zero_add]
          have hx2 : x^2≤x := by nlinarith
          have hdiv : D/x≤D/x^2 := div_le_div_of_nonneg_left hD (by positivity) hx2
          refine (add_le_add (mul_le_mul_of_nonneg_left hdiv (NNReal.coe_nonneg L)) le_rfl).trans_eq ?_
          ring
        · norm_num
          field_simp
          ring_nf
          exact le_rfl

theorem critical_amplitude_oscillation
    (h q dq : ℝ→ℝ) (a b C D ω θ : ℝ) (L : ℝ≥0) (degree : ℕ)
    (hdeg : degree≤1) (ha : 0<a) (hab : a≤b) (hb : b≤1)
    (hω : 1/a≤|ω|)
    (hC : 0≤C) (hD : 0≤D)
    (hl : LipschitzWith L h)
    (hqSmooth : ContDiffOn ℝ 1 q (Icc a b))
    (hq : ∀ x∈Icc a b, HasDerivAt q (dq x) x)
    (hqNZ : ∀ x∈Icc a b, q x≠0)
    (hh : ∀ x∈Icc a b, |h x|≤C*x^degree)
    (hqb : ∀ x∈Icc a b, |q x|≤D/x^(degree+1))
    (hdqb : ∀ x∈Icc a b, |dq x|≤D/x^(degree+2)) :
    |∫ x in a..b,h x*q x*Real.cos (ω*x+θ)|≤2*((C+(L:ℝ))*D) := by
  obtain ⟨hAC,hb1,hb2⟩ := critical_amplitude_product h q dq a b C D L degree hdeg ha hab hb hC hD hl hqSmooth hq hqNZ hh hqb hdqb
  exact critical_annulus_oscillatory_bound (fun x=>h x*q x) a b ω θ ((C+(L:ℝ))*D)
    ha hab hω (by positivity) hAC (hb1 a ⟨le_rfl,hab⟩) (hb1 b ⟨hab,le_rfl⟩) hb2

#print axioms amplitude_deriv_bound
#print axioms critical_amplitude_product
#print axioms critical_amplitude_oscillation
end CriticalOriginalConstant
