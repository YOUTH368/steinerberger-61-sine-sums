/- SPDX-License-Identifier: MIT -/
import SharpNoncommonRemainder
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Global SineSquareTail

/-- Actual distinct-mode product bound on a simple-root one-sided window;
the entire sine model error is retained, so no asymptotic substitution is
assumed. Constants are uniform over bounded Lipschitz tests. -/
theorem noncommon_actual_product_bound (ψ : ℝ→ℝ) (L : NNReal)
    (n a b : ℕ) (hn : 2≤n) (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (P Q G r u v : ℝ) (hP : 0<P) (hQ : 0<Q) (hu : r<u) (huv : u≤v) (hv : v-r≤1)
    (hs : ∀ x∈Icc u v, P*(x-r)≤circleGap ((a:ℝ)*x) ∧ Q≤circleGap ((b:ℝ)*x))
    (hψ : LipschitzWith L ψ) (hψval : ∀ x, |ψ x|≤G) :
    let A := G*(1/((2*P)*(2*Q)))+(L:ℝ)*(1/((2*P)*(2*Q)))+
      G*(Real.pi*(a:ℝ)/((2*P)^2*(2*Q))+Real.pi*(b:ℝ)/((2*P)*(2*Q)^2))
    let N := (2*(n:ℝ)+1)*Real.pi
    |(n:ℝ)*(∫ x in u..v, ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x))|≤
      (n:ℝ)*abelW n^2/8*(2*A/(|N*((a:ℝ)-b)| *(u-r))+2*A/(|N*((a:ℝ)+b)| *(u-r)))+
      (n:ℝ)*(G*abelW n^2*abelW (n+1)*(1/(16*P^2*Q)+1/(32*P*Q^2))*(1/(u-r)-1/(v-r))) := by
  dsimp only
  have hG := (abs_nonneg (ψ 0)).trans (hψval 0)
  let F := fun x : ℝ=>ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)
  let H := fun x : ℝ=>ψ x*scalarLead n ((a:ℝ)*x)*scalarLead n ((b:ℝ)*x)
  have hsin (x : ℝ) (hx : x∈Icc u v) :
      (2*P)*(x-r) ≤ |Real.sin (Real.pi*(a:ℝ)*x)| ∧ (2*Q) ≤ |Real.sin (Real.pi*(b:ℝ)*x)| := by
    have h := hs x hx
    have hA : 0<circleGap ((a:ℝ)*x) := (mul_pos hP (sub_pos.mpr (hu.trans_le hx.1))).trans_le h.1
    have hB : 0<circleGap ((b:ℝ)*x) := hQ.trans_le h.2
    simp only [mul_assoc,Stein61Global.abs_sin_eq_sin_circleGap]
    constructor
    · exact (mul_le_mul_of_nonneg_left h.1 (by norm_num)).trans (halfcell_sin_bounds _ hA (circleGap_bounds _).2).1
    · exact (mul_le_mul_of_nonneg_left h.2 (by norm_num)).trans (halfcell_sin_bounds _ hB (circleGap_bounds _).2).1
  have hFi : IntervalIntegrable F volume u v := by
    have h := actualTailPair_test_integrable n a b hn ha hb ψ hψ.continuous.measurable G hψval u v
    convert h using 1
    funext x
    unfold F actualTailPair
    ring
  have hL (m : ℕ) (hs0 : ∀ x∈Icc u v, Real.sin (Real.pi*((m:ℝ)*x))≠0) :
      ContinuousOn (fun x : ℝ=>scalarLead n ((m:ℝ)*x)) (Icc u v) := by
    unfold scalarLead abelU
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun x hx=>mul_ne_zero (by norm_num) (hs0 x hx)
  have hLa := hL a (fun x hx=>by
    rw [← mul_assoc]
    exact abs_pos.mp ((mul_pos (show 0<2*P by positivity) (sub_pos.mpr (hu.trans_le hx.1))).trans_le (hsin x hx).1))
  have hLb := hL b (fun x hx=>by
    rw [← mul_assoc]
    exact abs_pos.mp ((show 0<2*Q by positivity).trans_le (hsin x hx).2))
  have hHi : IntervalIntegrable H volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact (hψ.continuous.continuousOn.mul hLa).mul hLb
  have hR := noncommon_remainder_integral ψ n a b P Q G r u v hP hQ hu huv hv hs (fun x _=>hψval x)
  have hH := noncommon_lead_product_bound ψ L n a b ha hb hab (2*P) (2*Q) r u v G
    (by positivity) (by positivity) hu huv hv hG hψ (fun x _=>hψval x) hsin
  dsimp only at hH
  have he : |(∫ x in u..v,F x)-(∫ x in u..v,H x)| ≤
     G*abelW n^2*abelW (n+1)*(1/(16*P^2*Q)+1/(32*P*Q^2))*(1/(u-r)-1/(v-r)) := by
    rw [← intervalIntegral.integral_sub hFi hHi]
    have he (x : ℝ) : F x-H x=ψ x*(cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)-
       scalarLead n ((a:ℝ)*x)*scalarLead n ((b:ℝ)*x)) := by unfold F H; ring
    simp_rw [he]
    exact hR
  change |(n:ℝ)*(∫ x in u..v,F x)|≤_
  rw [show (n:ℝ)*(∫ x in u..v,F x)=(n:ℝ)*(∫ x in u..v,H x)+
    (n:ℝ)*((∫ x in u..v,F x)-(∫ x in u..v,H x)) by ring]
  refine (abs_add_le _ _).trans ?_
  refine add_le_add hH ?_
  rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤n by positivity)]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)

#print axioms noncommon_actual_product_bound
end SineSharpLower
