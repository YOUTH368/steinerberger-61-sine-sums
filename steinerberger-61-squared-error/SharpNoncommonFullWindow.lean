/- SPDX-License-Identifier: MIT -/
import SharpNoncommonRate
import SharpNoncommonSmallWindow
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

/-- Full one-sided simple-root or nonsingular window, including the tiny
cutoff interval. For every n with sufficient cutoff range, the true
off-diagonal contribution is O(1/n). -/
theorem noncommon_actual_window_rate (ψ : ℝ→ℝ) (L : NNReal)
    (n a b : ℕ) (hn : 2≤n) (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (P Q G r v : ℝ) (hP : 0<P) (hQ : 0<Q) (hr : 0≤r) (hcut : r+1/(n:ℝ)≤v) (hv : v≤1)
    (hs : ∀ x∈Icc r v, P*(x-r)≤circleGap ((a:ℝ)*x) ∧ Q≤circleGap ((b:ℝ)*x))
    (hψ : LipschitzWith L ψ) (hψval : ∀ x, |ψ x|≤G) :
    let A := G*(1/((2*P)*(2*Q)))+(L:ℝ)*(1/((2*P)*(2*Q)))+
      G*(Real.pi*(a:ℝ)/((2*P)^2*(2*Q))+Real.pi*(b:ℝ)/((2*P)*(2*Q)^2))
    |(n:ℝ)*(∫ x in r..v, ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x))|
      ≤ (A/(4*Real.pi)+G*(1/(16*P^2*Q)+1/(32*P*Q^2))+G*(1+diagonalNearConst)/(4*Q))/(n:ℝ) := by
  dsimp only
  let q := r+1/(n:ℝ)
  let F := fun x : ℝ=>ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)
  have hrq : r≤q := by dsimp [q]; linarith [show 0≤1/(n:ℝ) by positivity]
  have hFi (u w : ℝ) : IntervalIntegrable F volume u w := by
    have h := actualTailPair_test_integrable n a b hn ha hb ψ hψ.continuous.measurable G hψval u w
    convert h using 1
    funext x
    unfold F actualTailPair
    ring
  have hsmall := noncommon_actual_small_window_rate ψ n a b hn ha G Q r q hQ hr hrq
    (hcut.trans hv) (by dsimp [q]; ring_nf; exact le_rfl)
    (fun x hx=>(hs x ⟨hx.1.le,hx.2.trans hcut⟩).2) hψval
  have hlarge := noncommon_actual_large_window_rate ψ L n a b hn ha hb hab P Q G r v hP hQ hcut
    (by linarith) (fun x hx=>hs x ⟨hrq.trans hx.1,hx.2⟩) hψ hψval
  dsimp only at hlarge
  change |(n:ℝ)*(∫ x in r..v,F x)|≤_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hFi r q) (hFi q v),mul_add]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add hsmall hlarge).trans_eq ?_
  ring
#print axioms noncommon_actual_window_rate
end SineSharpLower
