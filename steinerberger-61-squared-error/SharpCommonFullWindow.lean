/- SPDX-License-Identifier: MIT -/
import SharpCommonRootRate
import SharpCommonSmallWindow
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

/-- Entire positive common-root cell, cutoff at 1/n split. -/
theorem common_actual_window_rate (ψ : ℝ→ℝ) (L : NNReal)
    (n a b : ℕ) (hn : 2≤n) (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (v G : ℝ) (hcut : 1/(n:ℝ)≤v) (hva : (a:ℝ)*v≤1/2) (hvb : (b:ℝ)*v≤1/2)
    (hψ : LipschitzWith L ψ) (hroot : ψ 0=0) (hψval : ∀ x, |ψ x|≤G) :
    |(n:ℝ)*(∫ x in (0:ℝ)..v,ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x))| ≤
    ((L:ℝ)*(diagonalNearConst+(1/(4*(a:ℝ)*b)+Real.pi/(4*(a:ℝ)*b))/(4*Real.pi) +
       (1/(16*(a:ℝ)^2*b)+1/(32*(a:ℝ)*b^2))))/(n:ℝ) := by
  let q := 1/(n:ℝ)
  let F := fun x : ℝ=>ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)
  have hFi (u w : ℝ) : IntervalIntegrable F volume u w := by
    have h := actualTailPair_test_integrable n a b hn ha hb ψ hψ.continuous.measurable G hψval u w
    convert h using 1
    funext x
    unfold F actualTailPair
    ring
  change |(n:ℝ)*(∫ x in (0:ℝ)..v,F x)|≤_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hFi 0 q) (hFi q v),mul_add]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add (common_actual_small_window_rate ψ L n a b hn ha hb hψ hroot)
    (common_actual_large_window_rate ψ L n a b hn ha hb hab v hcut hva hvb hψ hroot)).trans_eq (by ring)
#print axioms common_actual_window_rate
end SineSharpLower
