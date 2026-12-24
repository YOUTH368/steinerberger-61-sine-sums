/- SPDX-License-Identifier: MIT -/
import ActualNonresonantPhase
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace CriticalOriginalConstant
open Stein61 Stein61Rate SineSquareTail SineSharpLower SineResonance

def scalarAbelLeading (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((2*(n:ℝ)+1)*Real.pi*x)/(2*((n:ℝ)+1)*Real.sin (Real.pi*x))

theorem scalarAbelLeading_add_int (n : ℕ) (x : ℝ) (k : ℤ) :
    scalarAbelLeading n (x+(k:ℝ))=scalarAbelLeading n x := by
  have hE : (2*(n:ℝ)+1)*Real.pi*(x+(k:ℝ)) =
      (2*(n:ℝ)+1)*Real.pi*x+((((2*(n:ℤ)+1)*k:ℤ):ℝ))*Real.pi := by
    push_cast;ring
  have hE' : Real.pi*(x+(k:ℝ))=Real.pi*x+(k:ℝ)*Real.pi := by ring
  have hsgn : (-1:ℝ)^((2*(n:ℤ)+1)*k)=(-1:ℝ)^k := by
    rw [show (2*(n:ℤ)+1)*k=2*((n:ℤ)*k)+k by ring,zpow_add₀ (by norm_num : (-1:ℝ)≠0),
      zpow_mul]
    norm_num
  unfold scalarAbelLeading
  rw [hE,hE',Real.sin_add_int_mul_pi,Real.sin_add_int_mul_pi,hsgn]
  have hh : (-1:ℝ)^k≠0 := zpow_ne_zero k (by norm_num)
  rw [show 2*((n:ℝ)+1)*((-1:ℝ)^k*Real.sin (Real.pi*x))=
      (-1:ℝ)^k*(2*((n:ℝ)+1)*Real.sin (Real.pi*x)) by ring,
      mul_div_mul_left _ _ hh]

theorem sin_pi_add_int_abs (x : ℝ) (k : ℤ) :
    |Real.sin (Real.pi*(x+(k:ℝ)))|=|Real.sin (Real.pi*x)| := by
  rw [show Real.pi*(x+(k:ℝ))=Real.pi*x+(k:ℝ)*Real.pi by ring,Real.sin_add_int_mul_pi,
    abs_mul,abs_zpow]
  norm_num

/-- Actual Abel leading approximation globally away from the integers,
including arbitrary rational shifts and both sides of every root. -/
theorem scalar_abel_global (n : ℕ) (hn : 0<n) (x : ℝ)
    (hx : Real.sin (Real.pi*x)≠0) :
    |cosTailError n x-scalarAbelLeading n x|≤
      1/((n:ℝ)^2*|Real.sin (Real.pi*x)|^2) := by
  let t := Int.fract x
  let k := Int.floor x
  have hxE : t+(k:ℝ)=x := Int.fract_add_floor x
  have ht0 : 0<t := by
    have h := Int.fract_nonneg x
    by_contra! hh
    have he : t=0 := le_antisymm hh h
    rw [←hxE,he,zero_add,mul_comm,Real.sin_int_mul_pi] at hx
    exact hx rfl
  have ht1 : t<1 := Int.fract_lt_one x
  have hs : 0<Real.sin (Real.pi*t) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have h := scalar_abel_actual_unit n t ht0 ht1
  have hN : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  rw [←hxE,cosTailError_add_int,scalarAbelLeading_add_int,sin_pi_add_int_abs,abs_of_pos hs]
  have he : |cosTailError n t-scalarAbelLeading n t| =
      |2*Real.sin (Real.pi*t)*cosTailError n t-abelW n*abelU n t|/(2*Real.sin (Real.pi*t)) := by
    rw [←abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) hs),←abs_div]
    congr 1
    unfold scalarAbelLeading abelW abelU
    field_simp
    rw [abs_of_nonneg (by positivity : 0≤2*Real.sin (Real.pi*t))]
    ring
  rw [he]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  unfold abelW
  push_cast
  have hb : (n:ℝ)^2 ≤ 2*((n:ℝ)+1)*((n:ℝ)+2) := by nlinarith
  calc
    _ = 1/(2*((n:ℝ)+1)*((n:ℝ)+2)*Real.sin (Real.pi*t)^2) := by field_simp; ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem scalar_abel_leading_abs (n : ℕ) (hn : 0<n) (x : ℝ) :
    |scalarAbelLeading n x|≤1/(2*(n:ℝ)*|Real.sin (Real.pi*x)|) := by
  have hN : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  unfold scalarAbelLeading
  rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0≤2*((n:ℝ)+1))]
  by_cases hx : Real.sin (Real.pi*x)=0
  · simp [hx]
  · have hx0 := abs_pos.mpr hx
    calc
      _ ≤ 1/(2*((n:ℝ)+1)*|Real.sin (Real.pi*x)|) :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by gcongr;linarith)

#print axioms scalar_abel_global
#print axioms scalar_abel_leading_abs
end CriticalOriginalConstant
