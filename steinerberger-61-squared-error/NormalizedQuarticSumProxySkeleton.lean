/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticKRLPGAP
set_option warningAsError true
noncomputable section
open Finset Set Filter MeasureTheory
namespace NormalizedQuarticGap
open SingleModeSuperquadratic Stein61

def sumProxyCost (b c u v w : ℝ) : ℝ :=
  if 2*c≤b then 2*c*w+(b-2*c)*u else b*w+(2*c-b)*v

theorem sumProxy_test_abs (b c u v w x y z : ℝ) (hb : 0≤b) (hc : 0≤c)
    (hx : |x|≤u) (hy : |y|≤v) (hz : |z|≤v)
    (hxy : |x-y|≤w) (hxz : |x-z|≤w) :
    |b*x-c*y-c*z|≤sumProxyCost b c u v w := by
  unfold sumProxyCost
  by_cases h : 2*c≤b
  · rw [if_pos h]
    have he : b*x-c*y-c*z=c*(x-y)+c*(x-z)+(b-2*c)*x := by ring
    rw [he]
    have h1 := abs_add_le (c*(x-y)+c*(x-z)) ((b-2*c)*x)
    have h2 := abs_add_le (c*(x-y)) (c*(x-z))
    simp only [abs_mul,abs_of_nonneg hc,abs_of_nonneg (show 0≤b-2*c by linarith)] at h1 h2
    linarith [mul_le_mul_of_nonneg_left hxy hc,mul_le_mul_of_nonneg_left hxz hc,
      mul_le_mul_of_nonneg_left hx (show 0≤b-2*c by linarith)]
  · rw [if_neg h]
    have he : b*x-c*y-c*z=(b/2)*(x-y)+(b/2)*(x-z)+(-(c-b/2))*y+(-(c-b/2))*z := by ring
    rw [he]
    have h1 := abs_add_le ((b/2)*(x-y)+(b/2)*(x-z)+(-(c-b/2))*y) ((-(c-b/2))*z)
    have h2 := abs_add_le ((b/2)*(x-y)+(b/2)*(x-z)) ((-(c-b/2))*y)
    have h3 := abs_add_le ((b/2)*(x-y)) ((b/2)*(x-z))
    have hc' : 0≤c-b/2 := by linarith [lt_of_not_ge h]
    have hb' : 0≤b/2 := by positivity
    simp only [abs_mul,abs_neg,abs_of_nonneg hc',abs_of_nonneg hb'] at h1 h2 h3
    linarith [mul_le_mul_of_nonneg_left hxy hb',mul_le_mul_of_nonneg_left hxz hb',
      mul_le_mul_of_nonneg_left hy hc',mul_le_mul_of_nonneg_left hz hc']

theorem sumProxy_saving (b c u v w : ℝ) (hb : 0≤b) (hc : 0≤c) (hwv : w≤v) :
    min b (2*c)*u≤b*u+2*c*v-sumProxyCost b c u v w := by
  unfold sumProxyCost
  by_cases h : 2*c≤b
  · rw [if_pos h,min_eq_right h]
    nlinarith [mul_le_mul_of_nonneg_left hwv hc]
  · rw [if_neg h,min_eq_left (le_of_lt (lt_of_not_ge h))]
    nlinarith [mul_le_mul_of_nonneg_left hwv hb]

/-- Arithmetic exhaustion of all budgets. The boundary boost is a single
feasible phase-zero objective; the comparison cap in the other branch is
the metric-proxy gain. Inputs remain explicit, not claims of actual
analytic constants. -/
theorem sumProxy_budget_split (P I β K m c Q₀ Q₂ : ℝ)
    (hβ : 0<β) (hK : 0<K) (hm : 0<m)
    (hboost : I+β≤P) (hP : Q₀≤P)
    (hupper : Q₂≤I+K*c) (hcompare : m*c≤Q₀-Q₂) :
    min (β/2) (m*(β/(2*K)))≤P-Q₂ := by
  by_cases h : c≤β/(2*K)
  · have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(β/(2*K))=β/2 := by field_simp
    rw [he] at hh
    exact (min_le_left _ _).trans (by linarith)
  · have hh := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) hm.le
    exact (min_le_right _ _).trans (by linarith)

#print axioms sumProxy_test_abs
#print axioms sumProxy_saving
#print axioms sumProxy_budget_split
end NormalizedQuarticGap
