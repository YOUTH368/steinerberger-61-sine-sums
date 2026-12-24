/- SPDX-License-Identifier: MIT -/
import MovingRingCoreJoined
set_option warningAsError true
noncomputable section
namespace SineMovingRing
open Set Stein61 Stein61Rate

/-- Any strictly positive moving-ring test value at a rational circle point
forces its reduced denominator to exceed 1/a. -/
theorem movingRing_positive_den_rational (a : ℝ) (r : ℚ)
    (hr : r∈Ioc (0:ℚ) 1) (hpos : 0<movingRing a (r:ℝ)) : 1<a*(r.den:ℝ) := by
  have hq : 0<(r.den:ℝ) := by exact_mod_cast Rat.den_pos r
  have hj : 0<r.num := Rat.num_pos.mpr hr.1
  have hx : (r:ℝ)∈Ioc (0:ℝ) 1 := by
    constructor
    · exact_mod_cast hr.1
    · exact_mod_cast hr.2
  have he : (r:ℝ)=(r.num:ℝ)/(r.den:ℝ) := by rw [Rat.cast_def]
  have hx1 : (r:ℝ)<1 := by
    by_contra! hh
    have heq : (r:ℝ)=1 := le_antisymm hx.2 hh
    rw [heq] at hpos
    simp [movingRing,circleGap] at hpos
  have hjq : r.num < (r.den:ℤ) := by
    rw [he] at hx1
    exact_mod_cast (div_lt_one hq).mp hx1
  have hjR : 1≤(r.num:ℝ) := by exact_mod_cast (show 1≤r.num by omega)
  have hjqR : (r.num:ℝ)+1≤(r.den:ℝ) := by
    exact_mod_cast (show r.num+1≤(r.den:ℤ) by omega)
  have hgap : 1/(r.den:ℝ)≤circleGap (r:ℝ) := by
    unfold circleGap
    rw [Int.fract_eq_self.mpr ⟨hx.1.le,hx1⟩,he]
    apply le_min
    · exact div_le_div_of_nonneg_right hjR hq.le
    · rw [le_sub_iff_add_le,←add_div]
      exact (div_le_one hq).2 (by linarith)
  have hlt : circleGap (r:ℝ)<a := by
    by_contra! hh
    unfold movingRing at hpos
    rw [max_eq_left (sub_nonpos.mpr hh),min_eq_right (circleGap_bounds (r:ℝ)).1] at hpos
    exact lt_irrefl _ hpos
  exact (div_lt_iff₀ hq).1 (hgap.trans_lt hlt)

theorem movingRing_rational_majorant (a : ℝ) (ha : 0<a) (r : ℚ)
    (hr : r∈Ioc (0:ℚ) 1) :
    movingRing a (r:ℝ)≤(a^2/2)*(r.den:ℝ) := by
  by_cases hpos : 0<movingRing a (r:ℝ)
  · have h := movingRing_positive_den_rational a r hr hpos
    calc
      _≤a/2 := movingRing_le a _ ha.le
      _=(a/2)*1 := by ring
      _≤(a/2)*(a*(r.den:ℝ)) := mul_le_mul_of_nonneg_left h.le (by positivity)
      _=_ := by ring
  · exact (not_lt.mp hpos).trans (by positivity)

#print axioms movingRing_rational_majorant
end SineMovingRing
