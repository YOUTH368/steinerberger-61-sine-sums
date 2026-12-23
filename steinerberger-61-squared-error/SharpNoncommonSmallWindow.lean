/- SPDX-License-Identifier: MIT -/
import SharpCommonSmallWindow
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

/-- On a short simple-root interval, the bounded factor is O(1/n),
while 2|T|≤1+T² avoids needing a pointwise bound at the singular root. -/
theorem noncommon_actual_small_window_rate (ψ : ℝ→ℝ)
    (n a b : ℕ) (hn : 2≤n) (ha : 0<a)
    (G Q u v : ℝ) (hQ : 0<Q) (hu : 0≤u) (huv : u≤v) (hv : v≤1)
    (hlen : v-u≤1/(n:ℝ))
    (hs : ∀ x∈Ioc u v, Q≤circleGap ((b:ℝ)*x))
    (hψval : ∀ x, |ψ x|≤G) :
    |(n:ℝ)*(∫ x in u..v,ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x))|
      ≤ G*(1+diagonalNearConst)/(4*Q*(n:ℝ)) := by
  have hG := (abs_nonneg (ψ 0)).trans (hψval 0)
  have hn0 : 0<(n:ℝ) := by
    have hh : (2:ℝ)≤n := by exact_mod_cast hn
    linarith
  have hW := abelW_pos n
  have hWle : abelW n≤1/(n:ℝ) := by
    unfold abelW
    exact one_div_le_one_div_of_le hn0 (by linarith)
  let F := fun x : ℝ=>ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)
  let C := G/(4*Q*(n:ℝ))
  let Maj := fun x : ℝ=>C*(1+cosTailError n ((a:ℝ)*x)^2)
  have hi := scalarSquare_dilate_integrable n a hn ha u v
  have hM : IntervalIntegrable Maj volume u v := ((intervalIntegrable_const (c:=1)).add hi).const_mul _
  have h := intervalIntegral.norm_integral_le_of_norm_le (f:=F) (g:=Maj) huv
    (Eventually.of_forall fun x hx=>by
      have hh := hs x hx
      have hdb : 0<circleGap ((b:ℝ)*x) := hQ.trans_le hh
      have hEb : |cosTailError n ((b:ℝ)*x)|≤abelW n/(2*Q) := by
        rw [scalarTail_eq_gap n ((b:ℝ)*x) hdb]
        refine (scalarTail_abs n _ hdb (circleGap_bounds _).2).trans ?_
        exact div_le_div_of_nonneg_left hW.le (by positivity) (by gcongr)
      have hEb' : |cosTailError n ((b:ℝ)*x)|≤1/(2*Q*(n:ℝ)) := by
        refine hEb.trans ?_
        simpa only [div_div, mul_comm] using div_le_div_of_nonneg_right hWle (show 0≤2*Q by positivity)
      rw [Real.norm_eq_abs]
      unfold F Maj
      rw [abs_mul,abs_mul]
      have hB := mul_le_mul (mul_le_mul_of_nonneg_right (hψval x) (abs_nonneg (cosTailError n ((a:ℝ)*x)))) hEb' (abs_nonneg (cosTailError n ((b:ℝ)*x))) (by positivity)
      refine hB.trans ?_
      have hA : 2*|cosTailError n ((a:ℝ)*x)|≤1+cosTailError n ((a:ℝ)*x)^2 := by
        nlinarith only [sq_nonneg (|cosTailError n ((a:ℝ)*x)|-1),sq_abs (cosTailError n ((a:ℝ)*x))]
      calc
        _ = C*(2*|cosTailError n ((a:ℝ)*x)|) := by unfold C; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hA (by dsimp [C]; positivity)) hM
  rw [Real.norm_eq_abs] at h
  change |(n:ℝ)*(∫ x in u..v,F x)|≤_
  rw [abs_mul,abs_of_nonneg hn0.le]
  refine (mul_le_mul_of_nonneg_left h hn0.le).trans ?_
  unfold Maj
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const,smul_eq_mul,mul_one]
  have hA := scalarSquare_dilate_integral_sub_le n a hn ha u v hu huv hv
  calc
    _ = ((n:ℝ)*C)*((v-u)+(∫ x in u..v,cosTailError n ((a:ℝ)*x)^2)) := by ring
    _ ≤ ((n:ℝ)*C)*(1/(n:ℝ)+diagonalNearConst/(n:ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hlen hA) (by dsimp [C]; positivity)
    _ = _ := by unfold C; field_simp
#print axioms noncommon_actual_small_window_rate
end SineSharpLower
