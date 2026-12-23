/- SPDX-License-Identifier: MIT -/
import CenteredSecondJoined
import SharpScalarAbelFinite
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology BigOperators
namespace SineSharpLower
open Stein61 Stein61Rate

theorem actual_scalar_abel_finite (n m : ℕ) (x : ℝ) :
    2*Real.sin (Real.pi*x)*(cosHarmonic (n+m) x-cosHarmonic n x) =
    abelW (n+m)*abelU (n+m) x-abelW n*abelU n x+
      ∑ i∈Finset.range m, abelW (n+i)*abelW (n+i+1)*abelU (n+i+1) x :=
  scalar_abel_finite n m x

theorem scalar_abel_remainder_finite (n m : ℕ) (x : ℝ)
    (hs : 0<Real.sin (Real.pi*x)) :
    |∑ i∈Finset.range m, abelW (n+i)*abelW (n+i+1)*abelU (n+i+1) x| ≤
      abelW n*abelW (n+1)/Real.sin (Real.pi*x) := by
  let w := fun i : ℕ=>abelW (n+i)*abelW (n+i+1)
  let a := (2*(n:ℝ)+3)*Real.pi*x-Real.pi/2
  let h := 2*Real.pi*x
  have hw0 (i : ℕ) : 0≤w i := mul_nonneg (abelW_pos _).le (abelW_pos _).le
  have hw : Antitone w := by
    intro i j hij
    exact mul_le_mul (abelW_antitone (by omega)) (abelW_antitone (by omega)) (abelW_pos _).le (abelW_pos _).le
  have hs' : 0<Real.sin (h/2) := by
    rw [show h/2=Real.pi*x by dsimp [h]; ring]
    exact hs
  have ht := weighted_cos_grid_abs_bound a h m hs' w hw0 hw
  have he (i : ℕ) : Real.cos (a+(i:ℝ)*h)=abelU (n+i+1) x := by
    rw [show a+(i:ℝ)*h=(2*((n+i+1:ℕ):ℝ)+1)*Real.pi*x-Real.pi/2 by dsimp [a,h]; push_cast; ring,
      Real.cos_sub_pi_div_two]
    rfl
  simp_rw [he] at ht
  rw [show h/2=Real.pi*x by dsimp [h]; ring] at ht
  simpa [w] using ht

theorem abel_endpoint_tendsto (n : ℕ) (x : ℝ) :
    Tendsto (fun m : ℕ=>abelW (n+m)*abelU (n+m) x) atTop (𝓝 0) := by
  have hshift : Tendsto (fun m : ℕ=>n+m) atTop atTop := by
    refine tendsto_atTop.2 fun k=>?_ 
    filter_upwards [eventually_ge_atTop k] with m hm
    omega
  have hB : ∀ᶠ m : ℕ in atTop, ‖abelW (n+m)*abelU (n+m) x‖≤abelW (n+m) := by
    filter_upwards [] with m
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (abelW_pos _)]
    exact (mul_le_mul_of_nonneg_left (abelU_abs _ _) (abelW_pos _).le).trans_eq (mul_one _)
  exact squeeze_zero_norm' hB (abelW_tendsto.comp hshift)

/-- Exact scalar next-order asymptotic envelope on the positive half-cell.
This is equivalent to a pointwise O((n² sin² πx)^-1) tail expansion. -/
theorem scalar_abel_actual (n : ℕ) (x : ℝ) (hx : 0<x) (hx2 : x≤1/2) :
    |2*Real.sin (Real.pi*x)*cosTailError n x-abelW n*abelU n x|
      ≤ abelW n*abelW (n+1)/Real.sin (Real.pi*x) := by
  have hs : 0<Real.sin (Real.pi*x) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hshift : Tendsto (fun m : ℕ=>n+m) atTop atTop := by
    refine tendsto_atTop.2 fun k=>?_
    filter_upwards [eventually_ge_atTop k] with m hm
    omega
  have hlim := (cosHarmonic_log_limit x hx hx2).comp hshift
  have ht : Tendsto (fun m : ℕ=>2*Real.sin (Real.pi*x)*(cosHarmonic (n+m) x-cosHarmonic n x)-
      abelW (n+m)*abelU (n+m) x+abelW n*abelU n x) atTop
      (𝓝 (2*Real.sin (Real.pi*x)*(-Real.log (2*Real.sin (Real.pi*x))-cosHarmonic n x)+
         abelW n*abelU n x)) := by
    simpa only [sub_zero,Function.comp_apply] using ((hlim.sub_const (cosHarmonic n x)).const_mul (2*Real.sin (Real.pi*x))).sub
      (abel_endpoint_tendsto n x) |>.add_const (abelW n*abelU n x)
  have hb := le_of_tendsto ht.abs (Eventually.of_forall fun m => by
    rw [actual_scalar_abel_finite n m x]
    have he : abelW (n+m)*abelU (n+m) x-abelW n*abelU n x+
        (∑ i∈Finset.range m,abelW (n+i)*abelW (n+i+1)*abelU (n+i+1) x)-
        abelW (n+m)*abelU (n+m) x+abelW n*abelU n x =
        ∑ i∈Finset.range m,abelW (n+i)*abelW (n+i+1)*abelU (n+i+1) x := by ring
    rw [he]
    exact scalar_abel_remainder_finite n m x hs)
  rw [show 2*Real.sin (Real.pi*x)*(-Real.log (2*Real.sin (Real.pi*x))-cosHarmonic n x)+abelW n*abelU n x =
      -(2*Real.sin (Real.pi*x)*cosTailError n x-abelW n*abelU n x) by
        unfold cosTailError; rw [abs_of_pos hs]; ring,abs_neg] at hb
  exact hb

#print axioms actual_scalar_abel_finite
#print axioms scalar_abel_remainder_finite
#print axioms scalar_abel_actual
end SineSharpLower
