/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticGapRational
import FiniteModeBLLimitAssembly
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace NormalizedQuarticGap
open SingleModeSuperquadratic Stein61

/-- Explicit two-way transport comparison at half and thirds, expressed
as a bound on every unit Lipschitz test. -/
theorem proxy_test_abs (b c x y z : ℝ) (hb : 0≤b) (hc : 0≤c)
    (hx : |x|≤1/2) (hy : |y|≤1/3) (hz : |z|≤1/3)
    (hxy : |x-y|≤1/6) (hxz : |x-z|≤1/6) :
    |b*x-c*y-c*z|≤proxyCost b c := by
  unfold proxyCost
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

def proxyCentered (s : Finset ℝ) (ν D v : ℝ→ℝ) : ℝ :=
  ∑ r∈s,D r*(v r-∑ t∈s,ν t*v t)

def proxyOrigin (s : Finset ℝ) (D v : ℝ→ℝ) : ℝ := ∑ r∈s,D r*(v r-v 0)

def originMean (s : Finset ℝ) (ν : ℝ→ℝ) : ℝ := ∑ r∈s,ν r*circleGap r

theorem proxyCentered_eq (s : Finset ℝ) (ν D v : ℝ→ℝ) :
    proxyCentered s ν D v=proxyOrigin s D v+
      (∑ r∈s,D r)*(v 0-∑ t∈s,ν t*v t) := by
  unfold proxyCentered proxyOrigin
  rw [Finset.sum_mul,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro r _
  ring

theorem proxyMean_abs (s : Finset ℝ) (ν v : ℝ→ℝ) (hν : ∀r∈s,0≤ν r)
    (hνsum : (∑ r∈s,ν r)=1)
    (hv : ∀r∈s,|v r-v 0|≤circleGap r) :
    |v 0-(∑ t∈s,ν t*v t)|≤originMean s ν := by
  have h : v 0-(∑ t∈s,ν t*v t)=∑ t∈s,ν t*(v 0-v t) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,hνsum,one_mul]
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold originMean
  apply sum_le_sum
  intro t ht
  rw [abs_mul,abs_of_nonneg (hν t ht),abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (hv t ht) (hν t ht)

theorem proxyCenter_upper (s : Finset ℝ) (ν D v : ℝ→ℝ) (hν : ∀r∈s,0≤ν r)
    (hνsum : (∑ r∈s,ν r)=1)
    (hv : ∀r∈s,|v r-v 0|≤circleGap r) :
    |proxyCentered s ν D v|≤|proxyOrigin s D v|+
      (∑ r∈s,|D r|)*originMean s ν := by
  rw [proxyCentered_eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  apply add_le_add_right
  have hd := Finset.abs_sum_le_sum_abs D s
  have he := proxyMean_abs s ν v hν hνsum hv
  exact mul_le_mul hd he (abs_nonneg _) (sum_nonneg fun _ _=>abs_nonneg _)

theorem proxyCenter_lower_distance (s : Finset ℝ) (ν B : ℝ→ℝ)
    (_hB : ∀r∈s,0≤B r) :
    proxyCentered s ν B circleGap =
      (∑ r∈s,B r*circleGap r)-(∑ r∈s,B r)*originMean s ν := by
  unfold proxyCentered originMean
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul]

#print axioms proxy_test_abs
#print axioms proxyCenter_upper
#print axioms proxyCenter_lower_distance
end NormalizedQuarticGap
