/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped BigOperators Interval
namespace NormalizedQuarticGap

/-- Exact integral cap on a positive real interval; no numerical
quadrature assumption is used. -/
theorem weightedQuartic_cell_cap (H : ℝ→ℝ) (a b w : ℝ)
    (ha : 0≤a) (hab : a≤b)
    (hi : IntervalIntegrable (fun x=>x*|H x|^4) volume a b)
    (hw : ∀x∈Icc a b, |H x|≤w) :
    (∫ x in a..b,x*|H x|^4) ≤ w^4*(b^2-a^2)/2 := by
  have hw0 : 0≤w := (abs_nonneg (H a)).trans (hw a ⟨le_rfl,hab⟩)
  have hmon : (∫ x in a..b,x*|H x|^4)≤∫ x in a..b,x*w^4 := by
    apply intervalIntegral.integral_mono_on hab hi
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
    intro x hx
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hw x hx) _) (ha.trans hx.1)
  rw [intervalIntegral.integral_mul_const,integral_id] at hmon
  calc
    _ ≤ (b^2-a^2)/2*w^4 := hmon
    _ = _ := by ring

/-- A left-endpoint interval plus a local Lipschitz envelope controls
every actual value on the cell. -/
theorem weightedQuartic_cell_from_left (H : ℝ→ℝ) (a b u C : ℝ)
    (ha : 0<a) (hab : a≤b) (hC : 0≤C) (hH : |H a|≤u)
    (hi : IntervalIntegrable (fun x=>x*|H x|^4) volume a b)
    (hLip : ∀x∈Icc a b, |H x-H a|≤C*(x-a)/a) :
    (∫ x in a..b,x*|H x|^4) ≤ (u+C*(b-a)/a)^4*(b^2-a^2)/2 := by
  apply weightedQuartic_cell_cap H a b _ ha.le hab hi
  intro x hx
  have hp : C*(x-a)/a≤C*(b-a)/a :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) hC) ha.le
  calc
    |H x| = |(H x-H a)+H a| := by ring_nf
    _ ≤ |H x-H a|+|H a| := abs_add_le _ _
    _ ≤ _ := add_le_add ((hLip x hx).trans hp) hH |>.trans_eq (add_comm _ _)

/-- Sum of exact upper cell integrals on any finite ordered mesh,
using actual interval integral additivity. -/
theorem weightedQuartic_grid_cap (H : ℝ→ℝ) (x : ℕ→ℝ) (w : ℕ→ℝ) (n : ℕ)
    (ha : ∀k∈Finset.Ico 0 n,0≤x k)
    (hstep : ∀k∈Finset.Ico 0 n,x k≤x (k+1))
    (hi : ∀k∈Finset.Ico 0 n,IntervalIntegrable (fun t=>t*|H t|^4) volume (x k) (x (k+1)))
    (hw : ∀k∈Finset.Ico 0 n,∀t∈Icc (x k) (x (k+1)), |H t|≤w k) :
    (∫ t in x 0..x n,t*|H t|^4) ≤ ∑k∈Finset.Ico 0 n,(w k)^4*((x (k+1))^2-(x k)^2)/2 := by
  rw [←intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.zero_le n) (fun k hk=>hi k (Finset.mem_Ico.mpr hk))]
  exact sum_le_sum (fun k hk=>weightedQuartic_cell_cap H _ _ _ (ha k hk) (hstep k hk) (hi k hk) (hw k hk))

theorem weightedQuartic_grid_from_left (H : ℝ→ℝ) (x u : ℕ→ℝ) (n : ℕ) (C : ℝ)
    (hC : 0≤C)
    (ha : ∀k∈Finset.Ico 0 n,0<x k)
    (hstep : ∀k∈Finset.Ico 0 n,x k≤x (k+1))
    (hi : ∀k∈Finset.Ico 0 n,IntervalIntegrable (fun t=>t*|H t|^4) volume (x k) (x (k+1)))
    (hu : ∀k∈Finset.Ico 0 n,|H (x k)|≤u k)
    (hLip : ∀k∈Finset.Ico 0 n,∀t∈Icc (x k) (x (k+1)),|H t-H (x k)|≤C*(t-x k)/(x k)) :
    (∫ t in x 0..x n,t*|H t|^4) ≤
      ∑k∈Finset.Ico 0 n,(u k+C*(x (k+1)-x k)/(x k))^4*((x (k+1))^2-(x k)^2)/2 := by
  rw [←intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.zero_le n) (fun k hk=>hi k (Finset.mem_Ico.mpr hk))]
  exact sum_le_sum (fun k hk=>weightedQuartic_cell_from_left H _ _ _ C
    (ha k hk) (hstep k hk) hC (hu k hk) (hi k hk) (hLip k hk))

#print axioms weightedQuartic_cell_cap
#print axioms weightedQuartic_grid_cap
#print axioms weightedQuartic_grid_from_left
end NormalizedQuarticGap
