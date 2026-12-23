/- SPDX-License-Identifier: MIT -/
import SharpZeroGroupWindowActual
import SharpPairPointwise
import GeneralLpPrefixIntegrable
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

/-- A periodic tent with a zero at the integer lattice and compact support
in the circle-distance variable. -/
def tentRing (α x : ℝ) : ℝ := min (circleGap x) (max 0 (α-circleGap x))

theorem tentRing_nonneg (α x : ℝ) : 0≤tentRing α x :=
  le_min (circleGap_bounds x).1 (le_max_left _ _)

theorem tentRing_le (α x : ℝ) (hα : 0≤α) : tentRing α x≤α/2 := by
  unfold tentRing
  by_cases hx : circleGap x≤α/2
  · exact (min_le_left _ _).trans hx
  · exact (min_le_right _ _).trans (max_le (by linarith) (by linarith))

theorem tentRing_periodic (α : ℝ) : Function.Periodic (tentRing α) 1 := by
  intro x
  unfold tentRing circleGap
  rw [show x+1=x+((1:ℤ):ℝ) by norm_num,Int.fract_add_intCast]

theorem tentRing_lip_one (α x y : ℝ) : |tentRing α x-tentRing α y|≤|x-y| := by
  have hxy := circleGap_le_abs_sub_add x y
  have hyx := circleGap_le_abs_sub_add y x
  rw [abs_sub_comm y x] at hyx
  have h (u v D : ℝ) (hD : 0≤D) (hu : u≤v+D) (hv : v≤u+D) :
      min u (max 0 (α-u)) ≤ min v (max 0 (α-v))+D := by
    have h1 : min u (max 0 (α-u))≤v+D := (min_le_left _ _).trans hu
    have h2 : min u (max 0 (α-u))≤max 0 (α-v)+D := by
      apply (min_le_right _ _).trans
      apply max_le
      · exact add_nonneg (le_max_left _ _) hD
      · have ht : α-v≤max 0 (α-v) := le_max_right _ _
        linarith
    calc
      _ ≤ min (v+D) (max 0 (α-v)+D) := le_min h1 h2
      _ = _ := min_add_add_right _ _ _
  have h₁ := h (circleGap x) (circleGap y) |x-y| (abs_nonneg _) (by linarith) (by linarith)
  have h₂ := h (circleGap y) (circleGap x) |x-y| (abs_nonneg _) (by linarith) (by linarith)
  rw [abs_le]
  unfold tentRing
  constructor <;> linarith

theorem tentRing_gap_eq_min_unit (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    circleGap x=min x (1-x) := by
  by_cases h : x=1
  · subst x
    norm_num [circleGap]
  · have hx1 : x<1 := lt_of_le_of_ne hx.2 h
    unfold circleGap
    rw [Int.fract_eq_self.mpr ⟨hx.1,hx1⟩]

theorem tentRing_eq_on_window (α x : ℝ) (hα : 0<α) (hα1 : α≤1)
    (hx : x∈Icc (α/4) (α/2)) : tentRing α x=x := by
  have hx0 : 0≤x := by linarith [hx.1]
  have hx1 : x≤1 := by linarith [hx.2]
  rw [tentRing,tentRing_gap_eq_min_unit x ⟨hx0,hx1⟩,
    min_eq_left (by linarith [hx.2] : x≤1-x),
    max_eq_right (by linarith [hx.2] : 0≤α-x),
    min_eq_left (by linarith [hx.2] : x≤α-x)]

theorem tentRing_zero_of_far (α x : ℝ) (hx : α≤circleGap x) :
    tentRing α x=0 := by
  rw [tentRing,max_eq_left (sub_nonpos.mpr hx),min_eq_right (circleGap_bounds x).1]

theorem tentRing_rational_denominator (α : ℝ) (q j : ℕ) (hq : 0<q)
    (hj : 0<j) (hjq : j<q) (hpos : 0<tentRing α ((j:ℝ)/(q:ℝ))) :
    1<α*(q:ℝ) := by
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hjR : 1≤(j:ℝ) := by exact_mod_cast hj
  have hjqR : (j:ℝ)+1≤(q:ℝ) := by exact_mod_cast hjq
  have hx : (j:ℝ)/(q:ℝ)∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hqR).2 (by linarith)⟩
  have hf : (1:ℝ)/(q:ℝ)≤circleGap ((j:ℝ)/(q:ℝ)) := by
    rw [tentRing_gap_eq_min_unit _ hx]
    apply le_min
    · exact div_le_div_of_nonneg_right hjR hqR.le
    · rw [le_sub_iff_add_le,←add_div]
      exact (div_le_one hqR).2 (by linarith)
  have hlt : circleGap ((j:ℝ)/(q:ℝ))<α := by
    by_contra! h
    rw [tentRing_zero_of_far _ _ h] at hpos
    exact (lt_irrefl 0) hpos
  exact (div_lt_iff₀ hqR).1 (hf.trans_lt hlt)
#print axioms tentRing_lip_one
#print axioms tentRing_rational_denominator
end SineSharpLower
